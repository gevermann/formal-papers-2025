module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Jasra, Abylay Zhumekenov, "Asymptotic
   Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation",
   arXiv:2504.06603v2, https://arxiv.org/abs/2504.06603v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06603.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Uniform $V^r$-Geometric Ergodicity and Poisson Equation Regularity (Appendix A, Lemmas A.1–A.3)

Establishes uniform $V^r$-geometric ergodicity (`\eqref{eq:lem12}`), Poisson equation existence,
weighted bounds (`\eqref{eq:lem41}`), and spatial/level/parameter regularity of Poisson equation
solutions for *Asymptotic Variance in the Central Limit Theorem for Multilevel Markovian Stochastic
Approximation* (`arXiv:2504.06603`, Appendix A):

1. **Power-rescaled drift and uniform $V^r$-geometric ergodicity (`\eqref{eq:lem12}`)**:
   `rpow_drift_of_satisfiesUnivariateDrift` and `uniform_rpow_geometric_ergodic`, proving
   $|\{K_{\theta, l}^n - \pi_{\theta, l}\}(\varphi)|_{V_{\theta, l}^r} \le M_r \rho_r^n
   |\varphi|_{V_{\theta, l}^r}$ with constants $M_r > 0, \rho_r \in (0, 1)$ uniform in
   $(\theta, l) \in \mathbb{R} \times \mathbb{N}_0$.
2. **Poisson equation series and weighted bounds (`\eqref{eq:pois_eq}`, `\eqref{eq:lem41}`)**:
   `summable_poissonSol`, `abs_poissonSol_le`, `abs_markovOpFun_poissonSol_le`,
   `poissonSol_sub_markovOpFun_eq`, and `abs_poissonSol_H_le`.
3. **Lemma A.1 (`\label{lem:pois_cont}`)**: spatial $\mathcal{D}$-Lipschitz continuity of
   $\widehat{\varphi}_{\theta, l}$ and $K_{\theta, l}(\widehat{\varphi}_{\theta, l})$.
4. **Lemma A.2 (`\label{lem:pois_perturb}`)**: level-perturbation bounds for
   $\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}$ and
   $K_{\theta, l}(\widehat{\varphi}_{\theta, l}) - K_{\theta, l-1}(\widehat{\varphi}_{\theta, l-1})$
   via finite-sum operator telescoping (`\eqref{eq:lem11}`).
5. **Lemma A.3 (`\label{lem:pois_cont_theta}`)**: parameter-Hölder continuity of
   $\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta', l}$ and
   $K_{\theta, l}(\widehat{\varphi}_{\theta, l}) - K_{\theta', l}(\widehat{\varphi}_{\theta', l})$.

## Main declarations

* `Papers.«arxiv-2504.06603».rpow_drift_of_satisfiesUnivariateDrift`,
  `Papers.«arxiv-2504.06603».uniform_rpow_geometric_ergodic`.
* `Papers.«arxiv-2504.06603».summable_poissonSol`,
  `Papers.«arxiv-2504.06603».abs_poissonSol_le`,
  `Papers.«arxiv-2504.06603».abs_markovOpFun_poissonSol_le`,
  `Papers.«arxiv-2504.06603».poissonSol_sub_markovOpFun_eq`,
  `Papers.«arxiv-2504.06603».abs_poissonSol_H_le`.
* `Papers.«arxiv-2504.06603».poissonSol_lipschitz_bound` (`\label{lem:pois_cont}`).
* `Papers.«arxiv-2504.06603».poissonSol_perturb_le`,
  `Papers.«arxiv-2504.06603».markovOpFun_poissonSol_perturb_le`,
  `Papers.«arxiv-2504.06603».poissonSol_perturb_le_of_diff_bound` (`\label{lem:pois_perturb}`).
* `Papers.«arxiv-2504.06603».poissonSol_holder_theta_le` (`\label{lem:pois_cont_theta}`).

## Source correspondence

* `main.tex`, Section 3.1 (Poisson equation, line 453) &
  Appendix A (`\label{eq:pois_eq}`, `\eqref{eq:lem12}`, `\eqref{eq:lem41}`):
  `uniform_rpow_geometric_ergodic`, `poissonSol_sub_markovOpFun_eq`, `abs_poissonSol_H_le`.
* `main.tex`, Appendix A, Lemma A.1 (`\label{lem:pois_cont}`):
  `poissonSol_lipschitz_bound`.
* `main.tex`, Appendix A, Lemma A.2 (`\label{lem:pois_perturb}`):
  `poissonSol_perturb_le`, `markovOpFun_poissonSol_perturb_le`,
  `poissonSol_perturb_le_of_diff_bound`.
* `main.tex`, Appendix A, Lemma A.3 (`\label{lem:pois_cont_theta}`):
  `poissonSol_holder_theta_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

/-! ### 1. Power-Rescaled Foster–Lyapunov Drift and Uniform $V^r$-Geometric Ergodicity -/

section UniformErgodicity

variable {X : Type*} [MeasurableSpace X]

private lemma rpow_le_tangent_of_pos {a u r : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    u ^ r ≤ a ^ r + r * a ^ (r - 1) * (u - a) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hr0 (sub_nonneg.mpr hr1)
    (div_nonneg hu ha.le) zero_le_one (add_sub_cancel r 1)
  rw [Real.one_rpow, mul_one, Real.div_rpow hu ha.le, div_le_iff₀ (Real.rpow_pos_of_pos ha r)]
    at hgm
  rw [Real.rpow_sub ha, Real.rpow_one]
  have hid : (r * (u / a) + (1 - r) * 1) * a ^ r = a ^ r + r * (a ^ r / a) * (u - a) := by
    field_simp [ha.ne']
    ring
  linarith

/-- Jensen-type power-rescaled Foster–Lyapunov drift: if $\kappa$ satisfies univariate drift with
Lyapunov function $V : X \to [1, \infty)$ and parameters $(\lambda, b)$, then for every $r \in
(0, 1]$, $W(x) := V(x)^r - 1 \ge 0$ satisfies $\int W\,\mathrm{d}(\kappa x) \le \lambda^r W(x)
+ (\lambda^r + b^r)$. -/
theorem rpow_drift_of_satisfiesUnivariateDrift {κ : Kernel X X} [IsMarkovKernel κ]
    {C : Set X} {V : X → ℝ} {lam b r : ℝ}
    (hdrift : SatisfiesUnivariateDrift κ C V lam b) (hr : r ∈ Set.Ioc (0 : ℝ) 1) (x : X) :
    Integrable (fun y ↦ (V y) ^ r - 1) (κ x) ∧
      ∫ y, ((V y) ^ r - 1) ∂(κ x) ≤
        lam ^ r * ((V x) ^ r - 1) + (lam ^ r + b ^ r) := by
  have hVr_meas : Measurable (fun y ↦ (V y) ^ r) := hdrift.measurable.pow_const r
  have hVr_le : ∀ y, (V y) ^ r ≤ V y := fun y ↦
    Real.rpow_le_self_of_one_le (hdrift.one_le y) hr.2
  have hVr_int : Integrable (fun y ↦ (V y) ^ r) (κ x) :=
    (hdrift.integrable x).mono' hVr_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hdrift.one_le y)) r)]
        exact hVr_le y)
  refine ⟨hVr_int.sub (integrable_const 1), ?_⟩
  set a := ∫ y, V y ∂(κ x)
  have ha_ge1 : 1 ≤ a := by
    simpa [probReal_univ] using
      integral_mono (integrable_const (1 : ℝ)) (hdrift.integrable x) hdrift.one_le
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
  have hjensen : ∫ y, (V y) ^ r ∂(κ x) ≤ a ^ r := by
    have hpt : ∀ y, (V y) ^ r ≤ a ^ r + r * a ^ (r - 1) * (V y - a) := fun y ↦
      rpow_le_tangent_of_pos ha_pos (zero_le_one.trans (hdrift.one_le y)) hr.1.le hr.2
    have hsub_int : Integrable (fun y ↦ V y - a) (κ x) :=
      (hdrift.integrable x).sub (integrable_const a)
    have hlin : Integrable (fun y ↦ a ^ r + r * a ^ (r - 1) * (V y - a)) (κ x) :=
      (integrable_const _).add (hsub_int.const_mul _)
    calc ∫ y, (V y) ^ r ∂(κ x)
        ≤ ∫ y, (a ^ r + r * a ^ (r - 1) * (V y - a)) ∂(κ x) := integral_mono hVr_int hlin hpt
      _ = a ^ r + r * a ^ (r - 1) * (a - a) := by
          rw [integral_add (integrable_const _) (hsub_int.const_mul _),
            integral_const, integral_const_mul,
            integral_sub (hdrift.integrable x) (integrable_const a),
            integral_const, probReal_univ, one_smul, one_smul]
      _ = a ^ r := by ring
  have ha_le : a ≤ lam * V x + b := hdrift.integral_le_add x
  have har_le : a ^ r ≤ lam ^ r * (V x) ^ r + b ^ r := by
    calc a ^ r ≤ (lam * V x + b) ^ r := Real.rpow_le_rpow ha_pos.le ha_le hr.1.le
      _ ≤ (lam * V x) ^ r + b ^ r :=
          Real.rpow_add_le_add_rpow
            (mul_nonneg hdrift.lam_nonneg (zero_le_one.trans (hdrift.one_le x)))
            hdrift.b_nonneg hr.1.le hr.2
      _ = lam ^ r * (V x) ^ r + b ^ r := by
          rw [Real.mul_rpow hdrift.lam_nonneg (zero_le_one.trans (hdrift.one_le x))]
  rw [integral_sub hVr_int (integrable_const 1), integral_const, probReal_univ, one_smul]
  have h1_le_lam : lam ^ r ≤ 1 := Real.rpow_le_one hdrift.lam_nonneg hdrift.lam_lt_one.le hr.1.le
  linarith

private lemma integrable_comp_of_linear_drift {κ : Kernel X X}
    {W : X → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + K)
    {μ : Measure X} [IsFiniteMeasure μ] (hWμ : Integrable W μ) :
    Integrable W (κ ∘ₘ μ) ∧ ∫ y, W y ∂(κ ∘ₘ μ) ≤ γ * ∫ x, W x ∂μ + K * μ.real univ := by
  have hint_inner : Integrable (fun x ↦ ∫ y, W y ∂(κ x)) μ := by
    refine ((hWμ.const_mul γ).add (integrable_const K)).mono'
      (hW.stronglyMeasurable.integral_kernel).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hW0)]
    exact (hdrift x).2
  have hcomp_int : Integrable W ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [ProbabilityTheory.integrable_comp_iff hW.aestronglyMeasurable]
    simp only [Kernel.const_apply]
    refine ⟨ae_of_all _ fun x ↦ (hdrift x).1, ?_⟩
    exact hint_inner.congr (ae_of_all _ fun x ↦
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hW0 y)]))
  refine ⟨by rwa [Measure.comp_eq_comp_const_apply], ?_⟩
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hcomp_int, Kernel.const_apply]
  calc ∫ x, ∫ y, W y ∂(κ x) ∂μ
      ≤ ∫ x, (γ * W x + K) ∂μ :=
        integral_mono hint_inner ((hWμ.const_mul γ).add (integrable_const K)) fun x ↦ (hdrift x).2
    _ = γ * ∫ x, W x ∂μ + K * μ.real univ := by
        rw [integral_add (hWμ.const_mul γ) (integrable_const K), integral_const_mul,
          integral_const, smul_eq_mul, mul_comm (μ.real univ) K]

private lemma global_doeblin_drift_contraction [Nonempty X] {κ : Kernel X X} [IsMarkovKernel κ]
    {W : X → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    {γ K eps : ℝ} (hγ1 : γ < 1) (hK0 : 0 ≤ K) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + K)
    {ν : Measure X} (hmin : IsDoeblinMinorized κ eps ν) :
    let β : ℝ := eps / (2 * (K + 1))
    let ρ : ℝ := max (1 - eps / 2) γ
    0 < β ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        Integrable W μ₁ → Integrable W μ₂ →
        weightedTVDist (fun x ↦ 1 + β * W x) (μ₁.bind κ) (μ₂.bind κ) ≤
          ρ * weightedTVDist (fun x ↦ 1 + β * W x) μ₁ μ₂ := by
  intro β ρ
  have hK1 : 0 < K + 1 := by linarith
  have hβ0 : 0 < β := div_pos heps0 (by linarith)
  have hρ0 : 0 < ρ := (by linarith : (0 : ℝ) < 1 - eps / 2).trans_le (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (by linarith) hγ1
  refine ⟨hβ0, ⟨hρ0, hρ1⟩, fun μ₁ μ₂ _ _ hW1 hW2 ↦ ?_⟩
  have hW1k : Integrable W (μ₁.bind κ) := (integrable_comp_of_linear_drift hW hW0 hdrift hW1).1
  have hW2k : Integrable W (μ₂.bind κ) := (integrable_comp_of_linear_drift hW hW0 hdrift hW2).1
  rw [weightedTVDist_one_add_mul hW hW0 hβ0.le hW1k hW2k,
    weightedTVDist_one_add_mul hW hW0 hβ0.le hW1 hW2]
  have htv_contr : tvDist (μ₁.bind κ) (μ₂.bind κ) ≤ (1 - eps) * tvDist μ₁ μ₂ := by
    have huniv : μ₁ univ = μ₂ univ := by simp
    have hdob := tvDist_comp_le_mul_dobrushinCoeff κ huniv
    exact hdob.trans (mul_le_mul_of_nonneg_right hmin.dobrushinCoeff_le tvDist_nonneg)
  set σ : Measure X := μ₁ ⊓ μ₂
  set P : Measure X := μ₁ - σ
  set N : Measure X := μ₂ - σ
  have hfinσ : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
  have hfinP : IsFiniteMeasure P := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have hfinN : IsFiniteMeasure N := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hμ₁_eq : σ + P = μ₁ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hμ₂_eq : σ + N = μ₂ := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hWP : Integrable W P := hW1.mono_measure Measure.sub_le
  have hWN : Integrable W N := hW2.mono_measure Measure.sub_le
  have hWPk := integrable_comp_of_linear_drift hW hW0 hdrift hWP
  have hWNk := integrable_comp_of_linear_drift hW hW0 hdrift hWN
  have hbind_add : ∀ a b : Measure X, (a + b).bind κ = a.bind κ + b.bind κ := fun a b ↦ by
    ext A hA
    rw [Measure.bind_apply hA κ.aemeasurable, lintegral_add_measure, _root_.add_apply,
      Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
  have hbind_mono : ∀ {a b : Measure X}, a ≤ b → a.bind κ ≤ b.bind κ := fun {a b} hab ↦
    Measure.le_iff.2 fun A hA ↦ by
      rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
      exact lintegral_mono' hab le_rfl
  have hw_le : weightedTVDist W (μ₁.bind κ) (μ₂.bind κ) ≤
      γ * weightedTVDist W μ₁ μ₂ + K * tvDist μ₁ μ₂ := by
    rw [weightedTVDist_eq_integral_sub_inf hW hW0 hW1k hW2k,
      weightedTVDist_eq_integral_sub_inf hW hW0 hW1 hW2]
    have : IsFiniteMeasure ((⇑κ ∘ₘ μ₁) ⊓ (⇑κ ∘ₘ μ₂)) :=
      isFiniteMeasure_of_le (⇑κ ∘ₘ μ₁) inf_le_left
    have hinf_ge : σ.bind κ ≤ (μ₁.bind κ) ⊓ (μ₂.bind κ) :=
      le_inf (hbind_mono inf_le_left) (hbind_mono inf_le_right)
    have hsub1 : μ₁.bind κ - (μ₁.bind κ) ⊓ (μ₂.bind κ) ≤ P.bind κ := by
      refine Measure.le_iff.2 fun A hA ↦ ?_
      have h1m : μ₁.bind κ = σ.bind κ + P.bind κ := by rw [← hμ₁_eq, hbind_add]
      have h1 : μ₁.bind κ A = σ.bind κ A + P.bind κ A := by
        simpa [_root_.add_apply] using congrArg (fun m : Measure X ↦ m A) h1m
      rw [Measure.sub_apply hA inf_le_left, tsub_le_iff_left, h1, add_comm (σ.bind κ A),
        add_comm ((⇑κ ∘ₘ μ₁ ⊓ ⇑κ ∘ₘ μ₂) A)]
      exact add_le_add_right (Measure.le_iff.1 hinf_ge A hA) _
    have hsub2 : μ₂.bind κ - (μ₁.bind κ) ⊓ (μ₂.bind κ) ≤ N.bind κ := by
      refine Measure.le_iff.2 fun A hA ↦ ?_
      have h2m : μ₂.bind κ = σ.bind κ + N.bind κ := by rw [← hμ₂_eq, hbind_add]
      have h2 : μ₂.bind κ A = σ.bind κ A + N.bind κ A := by
        simpa [_root_.add_apply] using congrArg (fun m : Measure X ↦ m A) h2m
      rw [Measure.sub_apply hA inf_le_right, tsub_le_iff_left, h2, add_comm (σ.bind κ A),
        add_comm ((⇑κ ∘ₘ μ₁ ⊓ ⇑κ ∘ₘ μ₂) A)]
      exact add_le_add_right (Measure.le_iff.1 hinf_ge A hA) _
    have hint1 : ∫ y, W y ∂(μ₁.bind κ - (μ₁.bind κ) ⊓ (μ₂.bind κ)) ≤ ∫ y, W y ∂(P.bind κ) :=
      integral_mono_measure hsub1 (ae_of_all _ hW0) hWPk.1
    have hint2 : ∫ y, W y ∂(μ₂.bind κ - (μ₁.bind κ) ⊓ (μ₂.bind κ)) ≤ ∫ y, W y ∂(N.bind κ) :=
      integral_mono_measure hsub2 (ae_of_all _ hW0) hWNk.1
    have htv_eq : tvDist μ₁ μ₂ = P.real univ + N.real univ := tvDist_eq_sub_inf_real_univ_add
    rw [htv_eq]
    linarith [hWPk.2, hWNk.2]
  have hβK : β * K ≤ eps / 2 := by
    have heq : β * K = (eps / 2) * (K / (K + 1)) := by dsimp [β]; field_simp [hK1.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hK1).mpr (le_add_of_nonneg_right zero_le_one))
      (div_nonneg heps0.le zero_le_two)).trans_eq (mul_one _)
  have h1_rho : 1 - eps + β * K ≤ ρ := by
    have hle1 : 1 - eps / 2 ≤ ρ := le_max_left _ _
    linarith
  have hγ_rho : γ ≤ ρ := le_max_right _ _
  have htv_nn : 0 ≤ tvDist μ₁ μ₂ := tvDist_nonneg
  have hw_nn : 0 ≤ weightedTVDist W μ₁ μ₂ := weightedTVDist_nonneg W μ₁ μ₂
  calc tvDist (μ₁.bind κ) (μ₂.bind κ) + β * weightedTVDist W (μ₁.bind κ) (μ₂.bind κ)
      ≤ (1 - eps) * tvDist μ₁ μ₂ + β * (γ * weightedTVDist W μ₁ μ₂ + K * tvDist μ₁ μ₂) := by
        gcongr
    _ = (1 - eps + β * K) * tvDist μ₁ μ₂ + β * (γ * weightedTVDist W μ₁ μ₂) := by ring
    _ ≤ ρ * tvDist μ₁ μ₂ + β * (ρ * weightedTVDist W μ₁ μ₂) := by gcongr
    _ = ρ * (tvDist μ₁ μ₂ + β * weightedTVDist W μ₁ μ₂) := by ring

/-- **Uniform $V^r$-geometric ergodicity (`\eqref{eq:lem12}`, Appendix A)**: given uniform global
Doeblin minorization `IsDoeblinMinorized κ eps ν` (`0 < eps < 1`) and uniform univariate drift
`SatisfiesUnivariateDrift κ C V lam b`, there exist $M_r > 0$ and $\rho_r \in (0, 1)$ depending
only on $(\lambda, b, \varepsilon, r)$ — independent of $(\kappa, V, \nu, \pi)$ — such that for
every $\kappa$-invariant probability measure $\pi$, state $x$, step $n$, and measurable $\varphi$
with $|\varphi(y)| \le C_\varphi V(y)^r$,
$$|K^n(\varphi)(x) - \pi(\varphi)| \le M_r C_\varphi V(x)^r \rho_r^n.$$ -/
theorem uniform_rpow_geometric_ergodic {lam b eps r : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hb0 : 0 ≤ b) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {X : Type*} [MeasurableSpace X]
        {κ : Kernel X X} [IsMarkovKernel κ] {C : Set X} {V : X → ℝ} {ν π : Measure X}
        [IsProbabilityMeasure π],
        IsDoeblinMinorized κ eps ν → SatisfiesUnivariateDrift κ C V lam b → κ.Invariant π →
        ∀ {φ : X → ℝ}, Measurable φ → ∀ {Cφ : ℝ}, 0 ≤ Cφ →
          (∀ y, |φ y| ≤ Cφ * (V y) ^ r) →
          ∀ (x : X) (n : ℕ),
            |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| ≤ M * Cφ * (V x) ^ r * ρ ^ n := by
  set γr : ℝ := lam ^ r
  set Kr : ℝ := lam ^ r + b ^ r
  have hγr0 : 0 ≤ γr := Real.rpow_nonneg hlam0 r
  have hγr1 : γr < 1 := Real.rpow_lt_one hlam0 hlam1 hr.1
  have hKr0 : 0 ≤ Kr := add_nonneg hγr0 (Real.rpow_nonneg hb0 r)
  set β : ℝ := eps / (2 * (Kr + 1))
  set ρ : ℝ := max (1 - eps / 2) γr
  have hβ0 : 0 < β := div_pos heps0 (by linarith)
  have hρ0 : 0 < ρ := (by linarith : (0 : ℝ) < 1 - eps / 2).trans_le (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (by linarith) hγr1
  set cβ : ℝ := min 1 β
  set Cβ : ℝ := max 1 β
  have hcβ : 0 < cβ := lt_min zero_lt_one hβ0
  have hCβ : 0 < Cβ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1γr : 0 < 1 - γr := sub_pos.mpr hγr1
  set M : ℝ := 2 * (cβ⁻¹ * (Cβ + (1 + β * (Kr / (1 - γr)))))
  have hM0 : 0 < M := by
    have : 0 < cβ⁻¹ * (Cβ + (1 + β * (Kr / (1 - γr)))) :=
      mul_pos (inv_pos.mpr hcβ) (by linarith [mul_nonneg hβ0.le (div_nonneg hKr0 h1γr.le)])
    linarith
  refine ⟨M, hM0, ρ, ⟨hρ0, hρ1⟩, ?_⟩
  intro X _ κ _ C V ν π _ hmin hdrift hinv φ hφ_meas Cφ hCφ hφ_le x n
  let W : X → ℝ := fun y ↦ (V y) ^ r - 1
  have hWm : Measurable W := (hdrift.measurable.pow_const r).sub measurable_const
  have hW0 : ∀ y, 0 ≤ W y := fun y ↦
    sub_nonneg.mpr (Real.one_le_rpow (hdrift.one_le y) hr.1.le)
  have hWdrift : ∀ y, Integrable W (κ y) ∧ ∫ z, W z ∂(κ y) ≤ γr * W y + Kr :=
    fun y ↦ rpow_drift_of_satisfiesUnivariateDrift hdrift hr y
  have : Nonempty X := ⟨x⟩
  have hcontr :=
    (global_doeblin_drift_contraction hWm hW0 hγr1 hKr0 heps0 heps1 hWdrift hmin).2.2
  have hWπ_pair := integrable_and_integral_le_of_drift_invariant hWm hW0 hγr1 hKr0 hWdrift hinv
  have hWπ : Integrable W π := hWπ_pair.1
  have hWπ_le : ∫ y, W y ∂π ≤ Kr / (1 - γr) := hWπ_pair.2
  have hWdir : Integrable W (Measure.dirac x) :=
    integrable_dirac' hWm.stronglyMeasurable (by simp)
  have hW_pow_int : ∀ k : ℕ, Integrable W ((κ ^ k) x) := by
    intro k
    induction k with
    | zero =>
      have h0 : (κ ^ 0 : Kernel X X) x = Measure.dirac x := by
        rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      rwa [h0]
    | succ m ihm =>
      have hm_step : (κ ^ (m + 1) : Kernel X X) x = κ ∘ₘ ((κ ^ m) x) := by
        have hpow : (κ ^ (m + 1) : Kernel X X) = κ ∘ₖ (κ ^ m) := by
          simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m
        rw [hpow, Kernel.comp_apply]
      rw [hm_step]
      exact (integrable_comp_of_linear_drift hWm hW0 hWdrift ihm).1
  have hpow_contr : ∀ k : ℕ,
      weightedTVDist (fun y ↦ 1 + β * W y) ((κ ^ k) x) π ≤
        ρ ^ k * weightedTVDist (fun y ↦ 1 + β * W y) (Measure.dirac x) π := by
    intro k
    induction k with
    | zero =>
      have h0 : (κ ^ 0 : Kernel X X) x = Measure.dirac x := by
        rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      rw [h0, pow_zero, one_mul]
    | succ k ih =>
      have hk_step : (κ ^ (k + 1) : Kernel X X) x = ((κ ^ k) x).bind κ := by
        have hpow : (κ ^ (k + 1) : Kernel X X) = κ ∘ₖ (κ ^ k) := by
          simpa only [Nat.add_comm k 1, pow_one] using Kernel.pow_add κ 1 k
        rw [hpow, Kernel.comp_apply]
      conv_lhs => rw [hk_step, ← hinv.def]
      calc weightedTVDist (fun y ↦ 1 + β * W y) (((κ ^ k) x).bind κ) (π.bind κ)
          ≤ ρ * weightedTVDist (fun y ↦ 1 + β * W y) ((κ ^ k) x) π :=
            hcontr _ _ (hW_pow_int k) hWπ
        _ ≤ ρ * (ρ ^ k * weightedTVDist (fun y ↦ 1 + β * W y) (Measure.dirac x) π) :=
            mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ρ ^ (k + 1) * weightedTVDist (fun y ↦ 1 + β * W y) (Measure.dirac x) π := by
            rw [pow_succ']; ring
  have hinit : weightedTVDist (fun y ↦ 1 + β * W y) (Measure.dirac x) π ≤
      (Cβ + (1 + β * (Kr / (1 - γr)))) * (V x) ^ r := by
    have hW10 : ∀ y, 0 ≤ 1 + β * W y := fun y ↦ by linarith [mul_nonneg hβ0.le (hW0 y)]
    refine (weightedTVDist_le_add_integral hW10 ((integrable_const 1).add (hWdir.const_mul β))
      ((integrable_const 1).add (hWπ.const_mul β))).trans ?_
    have hsm : StronglyMeasurable fun y ↦ 1 + β * W y :=
      (measurable_const.add (hWm.const_mul β)).stronglyMeasurable
    rw [integral_dirac' _ x hsm, integral_add (integrable_const 1) (hWπ.const_mul β),
      integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
    have h1_le_Vr : 1 ≤ (V x) ^ r := Real.one_le_rpow (hdrift.one_le x) hr.1.le
    have hWx_le : W x ≤ (V x) ^ r := by dsimp [W]; linarith
    have hC1 : 1 ≤ Cβ := le_max_left _ _
    have hC2 : β ≤ Cβ := le_max_right _ _
    have hconst_nn : 0 ≤ 1 + β * (Kr / (1 - γr)) := by
      linarith [mul_nonneg hβ0.le (div_nonneg hKr0 h1γr.le)]
    nlinarith [hW0 x]
  have hVrn : Integrable (fun y ↦ (V y) ^ r) ((κ ^ n) x) :=
    ((hW_pow_int n).add (integrable_const 1)).congr (ae_of_all _ fun y ↦ by simp [W])
  have hVrπ : Integrable (fun y ↦ (V y) ^ r) π :=
    (hWπ.add (integrable_const 1)).congr (ae_of_all _ fun y ↦ by simp [W])
  have hwtv_Vr : weightedTVDist (fun y ↦ (V y) ^ r) ((κ ^ n) x) π ≤
      cβ⁻¹ * ((Cβ + (1 + β * (Kr / (1 - γr)))) * (V x) ^ r * ρ ^ n) := by
    have hcomp : ∀ y, cβ * (V y) ^ r ≤ 1 + β * W y := fun y ↦ by
      have hc1 : cβ ≤ 1 := min_le_left _ _
      have hc2 : cβ ≤ β := min_le_right _ _
      have hWy : W y = (V y) ^ r - 1 := rfl
      nlinarith [hW0 y]
    have hWn_int : Integrable (fun y ↦ 1 + β * W y) ((κ ^ n) x) :=
      (integrable_const 1).add ((hW_pow_int n).const_mul β)
    have hWπ_int : Integrable (fun y ↦ 1 + β * W y) π := (integrable_const 1).add (hWπ.const_mul β)
    calc weightedTVDist (fun y ↦ (V y) ^ r) ((κ ^ n) x) π
        ≤ cβ⁻¹ * weightedTVDist (fun y ↦ 1 + β * W y) ((κ ^ n) x) π :=
          weightedTVDist_le_inv_mul_of_mul_le hcβ hVrn hVrπ hWn_int hWπ_int hcomp
      _ ≤ cβ⁻¹ * (ρ ^ n * ((Cβ + (1 + β * (Kr / (1 - γr)))) * (V x) ^ r)) :=
          mul_le_mul_of_nonneg_left ((hpow_contr n).trans
            (mul_le_mul_of_nonneg_left hinit (pow_nonneg hρ0.le n))) (inv_nonneg.mpr hcβ.le)
      _ = cβ⁻¹ * ((Cβ + (1 + β * (Kr / (1 - γr)))) * (V x) ^ r * ρ ^ n) := by ring
  have habs := abs_integral_sub_le_weightedTVDist (hVrn.const_mul Cφ) (hVrπ.const_mul Cφ)
    hφ_meas hφ_le
  rw [weightedTVDist_const_mul hCφ hVrn hVrπ] at habs
  calc |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π|
      ≤ Cφ * weightedTVDist (fun y ↦ (V y) ^ r) ((κ ^ n) x) π := habs
    _ ≤ Cφ * (cβ⁻¹ * ((Cβ + (1 + β * (Kr / (1 - γr)))) * (V x) ^ r * ρ ^ n)) :=
        mul_le_mul_of_nonneg_left hwtv_Vr hCφ
    _ ≤ M * Cφ * (V x) ^ r * ρ ^ n := by
        have hpos :
            0 ≤ Cφ * (cβ⁻¹ * ((Cβ + (1 + β * (Kr / (1 - γr)))) * (V x) ^ r * ρ ^ n)) := by
          have := Real.rpow_nonneg (zero_le_one.trans (hdrift.one_le x)) r
          positivity
        dsimp [M]
        linarith

/-- Integrability of $V^r$ under $n$-step kernel powers $\kappa^n(x, \cdot)$ from univariate
Foster–Lyapunov drift. -/
theorem integrable_rpow_pow_kernel {κ : Kernel X X} [IsMarkovKernel κ]
    {C : Set X} {V : X → ℝ} {lam b r : ℝ}
    (hdrift : SatisfiesUnivariateDrift κ C V lam b) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (x : X) (n : ℕ) :
    Integrable (fun y ↦ (V y) ^ r) ((κ ^ n) x) := by
  let W : X → ℝ := fun y ↦ (V y) ^ r - 1
  have hWm : Measurable W := (hdrift.measurable.pow_const r).sub measurable_const
  have hW0 : ∀ y, 0 ≤ W y := fun y ↦ sub_nonneg.mpr (Real.one_le_rpow (hdrift.one_le y) hr.1.le)
  have hWdrift : ∀ y, Integrable W (κ y) ∧ ∫ z, W z ∂(κ y) ≤ lam ^ r * W y + (lam ^ r + b ^ r) :=
    fun y ↦ rpow_drift_of_satisfiesUnivariateDrift hdrift hr y
  have hWn : Integrable W ((κ ^ n) x) := by
    induction n with
    | zero =>
      have h0 : (κ ^ 0 : Kernel X X) x = Measure.dirac x := by
        rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      rw [h0]
      exact integrable_dirac' hWm.stronglyMeasurable (by simp)
    | succ m ihm =>
      have hm_step : (κ ^ (m + 1) : Kernel X X) x = κ ∘ₘ ((κ ^ m) x) := by
        have hpow : (κ ^ (m + 1) : Kernel X X) = κ ∘ₖ (κ ^ m) := by
          simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m
        rw [hpow, Kernel.comp_apply]
      rw [hm_step]
      exact (integrable_comp_of_linear_drift hWm hW0 hWdrift ihm).1
  exact (hWn.add (integrable_const 1)).congr (ae_of_all _ fun y ↦ by simp [W])

end UniformErgodicity

/-! ### 2. Poisson Equation Series, Weighted Bounds (`\eqref{eq:lem41}`), and Poisson Identity -/

section PoissonEquation

variable {X : Type*} [MeasurableSpace X]

/-- Summability of the Poisson series `\eqref{eq:pois_eq}` under geometric $V^r$-ergodicity. -/
theorem summable_poissonSol {κ : Kernel X X} {π : Measure X} {V φ : X → ℝ}
    {M ρ r Cφ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ (x : X) (n : ℕ),
      |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| ≤ M * Cφ * (V x) ^ r * ρ ^ n) (x : X) :
    Summable (fun n : ℕ ↦ markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π) := by
  have hdom : Summable (fun n : ℕ ↦ (M * Cφ * (V x) ^ r) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  exact Summable.of_norm_bounded hdom fun n ↦ by
    rw [Real.norm_eq_abs]
    exact hgeom x n

/-- Weighted bound $|\widehat{\varphi}(x)| \le \frac{M}{1 - \rho} C_\varphi V(x)^r$ on the
Poisson equation solution. -/
theorem abs_poissonSol_le {κ : Kernel X X} {π : Measure X} {V φ : X → ℝ}
    {M ρ r Cφ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ (x : X) (n : ℕ),
      |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| ≤ M * Cφ * (V x) ^ r * ρ ^ n) (x : X) :
    |poissonSol κ π φ x| ≤ (M / (1 - ρ)) * Cφ * (V x) ^ r := by
  have hdom : Summable (fun n : ℕ ↦ (M * Cφ * (V x) ^ r) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hsum := summable_poissonSol hρ0 hρ1 hgeom x
  calc |poissonSol κ π φ x|
      ≤ ∑' n : ℕ, |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| := by
        simpa [poissonSol_def, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (M * Cφ * (V x) ^ r) * ρ ^ n :=
        hsum.norm.tsum_le_tsum (fun n ↦ by simpa [Real.norm_eq_abs] using hgeom x n) hdom
    _ = (M * Cφ * (V x) ^ r) * (1 - ρ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    _ = (M / (1 - ρ)) * Cφ * (V x) ^ r := by ring

/-- Action of $K$ on the Poisson solution:
$K(\widehat{\varphi})(x) = \sum_{n=0}^\infty (K^{n+1}(\varphi)(x) - \pi(\varphi))$. -/
theorem markovOpFun_poissonSol_eq_tsum_succ {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} {V φ : X → ℝ}
    {M ρ r Cφ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hφ_meas : Measurable φ) (hφ_le : ∀ y, |φ y| ≤ Cφ * (V y) ^ r)
    (hVr_pow_int : ∀ x n, Integrable (fun y ↦ (V y) ^ r) ((κ ^ n) x))
    (hgeom : ∀ (x : X) (n : ℕ),
      |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| ≤ M * Cφ * (V x) ^ r * ρ ^ n) (x : X) :
    markovOpFun κ (poissonSol κ π φ) x =
      ∑' n : ℕ, (markovOpFun (κ ^ (n + 1)) φ x - ∫ y, φ y ∂π) := by
  have hVr_int : ∀ z, Integrable (fun y ↦ (V y) ^ r) (κ z) := fun z ↦ by
    simpa [pow_one] using hVr_pow_int z 1
  let g : ℕ → X → ℝ := fun n z ↦ markovOpFun (κ ^ n) φ z - ∫ y, φ y ∂π
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    (hφ_meas.stronglyMeasurable.integral_kernel).measurable.sub measurable_const
  have hg_bound : ∀ n z, ‖g n z‖ ≤ (M * Cφ * ρ ^ n) * (V z) ^ r := fun n z ↦
    (hgeom z n).trans_eq (by ring)
  have hg_int : ∀ n, Integrable (g n) (κ x) := fun n ↦
    ((hVr_int x).const_mul (M * Cφ * ρ ^ n)).mono' (hg_meas n).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hg_bound n z)
  have hsum_int : Summable (fun n : ℕ ↦ ∫ z, ‖g n z‖ ∂(κ x)) := by
    have hdom : Summable (fun n : ℕ ↦ (M * Cφ * ∫ z, (V z) ^ r ∂(κ x)) * ρ ^ n) :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hdom
    calc ∫ z, ‖g n z‖ ∂(κ x)
        ≤ ∫ z, (M * Cφ * ρ ^ n) * (V z) ^ r ∂(κ x) :=
          integral_mono (hg_int n).norm ((hVr_int x).const_mul _) (hg_bound n)
      _ = (M * Cφ * ∫ z, (V z) ^ r ∂(κ x)) * ρ ^ n := by
          rw [integral_const_mul]; ring
  have hsum_enorm : (∑' n : ℕ, ∫⁻ z, ‖g n z‖ₑ ∂(κ x)) ≠ ⊤ := by
    have hcoe : (fun n : ℕ ↦ ∫⁻ z, ‖g n z‖ₑ ∂(κ x)) =
        fun n : ℕ ↦ ENNReal.ofReal (∫ z, ‖g n z‖ ∂(κ x)) := by
      ext n
      exact (ofReal_integral_norm_eq_lintegral_eNorm (hg_int n)).symm
    rw [hcoe]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum_int.toNNReal
  rw [markovOpFun_def, show poissonSol κ π φ = fun z ↦ ∑' n, g n z from rfl,
    integral_tsum (fun n ↦ (hg_int n).aestronglyMeasurable) hsum_enorm]
  refine tsum_congr fun n ↦ ?_
  have hstep : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := by
    simpa only [pow_one] using Kernel.pow_add κ n 1
  have hφ_comp : Integrable φ ((κ ^ (n + 1)) x) :=
    ((hVr_pow_int x (n + 1)).const_mul Cφ).mono' hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ_le y)
  have h1_int : Integrable (fun z ↦ markovOpFun (κ ^ n) φ z) (κ x) := by
    have h := (hg_int n).add (integrable_const (∫ y, φ y ∂π))
    exact h.congr (ae_of_all _ fun z ↦ by dsimp [g]; ring)
  dsimp only [g]
  rw [integral_sub h1_int (integrable_const _), integral_const, probReal_univ, one_smul]
  congr 1
  rw [markovOpFun_def, hstep]
  rw [hstep] at hφ_comp
  exact (Kernel.integral_comp hφ_comp).symm

/-- Weighted bound $|K(\widehat{\varphi})(x)| \le \frac{M}{1 - \rho} C_\varphi V(x)^r$. -/
theorem abs_markovOpFun_poissonSol_le {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} {V φ : X → ℝ}
    {M ρ r Cφ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hφ_meas : Measurable φ) (hφ_le : ∀ y, |φ y| ≤ Cφ * (V y) ^ r)
    (hVr_pow_int : ∀ x n, Integrable (fun y ↦ (V y) ^ r) ((κ ^ n) x))
    (hgeom : ∀ (x : X) (n : ℕ),
      |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| ≤ M * Cφ * (V x) ^ r * ρ ^ n) (x : X) :
    |markovOpFun κ (poissonSol κ π φ) x| ≤ (M / (1 - ρ)) * Cφ * (V x) ^ r := by
  rw [markovOpFun_poissonSol_eq_tsum_succ hρ0 hρ1 hφ_meas hφ_le hVr_pow_int hgeom x]
  have hsum : Summable (fun n : ℕ ↦ markovOpFun (κ ^ (n + 1)) φ x - ∫ y, φ y ∂π) :=
    (summable_poissonSol hρ0 hρ1 hgeom x).comp_injective (add_left_injective 1)
  have hdom : Summable (fun n : ℕ ↦ (M * Cφ * (V x) ^ r * ρ) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  calc |∑' n : ℕ, (markovOpFun (κ ^ (n + 1)) φ x - ∫ y, φ y ∂π)|
      ≤ ∑' n : ℕ, |markovOpFun (κ ^ (n + 1)) φ x - ∫ y, φ y ∂π| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (M * Cφ * (V x) ^ r * ρ) * ρ ^ n :=
        hsum.norm.tsum_le_tsum
          (fun n ↦ (hgeom x (n + 1)).trans_eq (by rw [pow_succ']; ring))
          hdom
    _ = (M * Cφ * (V x) ^ r * ρ) * (1 - ρ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    _ ≤ (M / (1 - ρ)) * Cφ * (V x) ^ r := by
        have hnn : 0 ≤ M * Cφ * (V x) ^ r := by
          have h0 : 0 ≤ M * Cφ * (V x) ^ r * ρ ^ 0 := (abs_nonneg _).trans (hgeom x 0)
          simpa using h0
        have hle : M * Cφ * (V x) ^ r * ρ ≤ M * Cφ * (V x) ^ r * 1 :=
          mul_le_mul_of_nonneg_left hρ1.le hnn
        calc (M * Cφ * (V x) ^ r * ρ) * (1 - ρ)⁻¹
            ≤ (M * Cφ * (V x) ^ r * 1) * (1 - ρ)⁻¹ :=
              mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr h1ρ.le)
          _ = (M / (1 - ρ)) * Cφ * (V x) ^ r := by ring

/-- **Poisson equation verification** (Section 3.1, line 453):
$\widehat{\varphi}(x) - K(\widehat{\varphi})(x) = \varphi(x) - \pi(\varphi)$. -/
theorem poissonSol_sub_markovOpFun_eq {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} {V φ : X → ℝ}
    {M ρ r Cφ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hφ_meas : Measurable φ) (hφ_le : ∀ y, |φ y| ≤ Cφ * (V y) ^ r)
    (hVr_pow_int : ∀ x n, Integrable (fun y ↦ (V y) ^ r) ((κ ^ n) x))
    (hgeom : ∀ (x : X) (n : ℕ),
      |markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π| ≤ M * Cφ * (V x) ^ r * ρ ^ n) (x : X) :
    poissonSol κ π φ x - markovOpFun κ (poissonSol κ π φ) x =
      φ x - ∫ y, φ y ∂π := by
  have hsum := summable_poissonSol hρ0 hρ1 hgeom x
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  have h0 : markovOpFun (κ ^ 0) φ x = φ x := by
    rw [markovOpFun_def, pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' _ x hφ_meas.stronglyMeasurable]
  rw [poissonSol_def, ← hsplit, h0,
    markovOpFun_poissonSol_eq_tsum_succ hρ0 hρ1 hφ_meas hφ_le hVr_pow_int hgeom x]
  ring

/-- Uniform growth bound `\eqref{eq:lem41}` for the Poisson solutions $\widehat{H}_{\theta, l}$
and $K_{\theta, l}(\widehat{H}_{\theta, l})$ with weight $V_{\theta, l}^{1/2}$:
there exists $C_H > 0$ independent of $(\theta, l, x)$ such that
$|\widehat{H}_{\theta, l}(x)| \le C_H (V_{\theta, l}(x))^{1/2}$ and
$|K_{\theta, l}(\widehat{H}_{\theta, l})(x)| \le C_H (V_{\theta, l}(x))^{1/2}$. -/
theorem abs_poissonSol_H_le {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M) :
    ∃ CH > 0, ∀ (θ : ℝ) (l : ℕ) (x : X),
      |poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l) x| ≤
          CH * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) ∧
        |markovOpFun (M.KLevel θ l)
            (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l)) x| ≤
          CH * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
  have hlam0 : 0 ≤ hA1.lam_level := (hA1.drift_level 0 0).lam_nonneg
  have hlam1 : hA1.lam_level < 1 := (hA1.drift_level 0 0).lam_lt_one
  have hb0 : 0 ≤ hA1.b_level := (hA1.drift_level 0 0).b_nonneg
  have hr : ((1 : ℝ) / 2) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Mr, hMr, ρr, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    uniform_rpow_geometric_ergodic hlam0 hlam1 hb0 hA1.eps_level_pos hA1.eps_level_lt_one hr
  set Cφ : ℝ := hA1.C5 * max 1 (Real.sqrt hA1.C5)
  have hCφ : 0 < Cφ := mul_pos hA1.C5_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨(Mr / (1 - ρr)) * Cφ,
    mul_pos (div_pos hMr (sub_pos.mpr hρ1)) hCφ, fun θ l x ↦ ?_⟩
  have := hA1.isMarkovKernel_KLevel θ l
  have := hA1.isProbabilityMeasure_piLevel θ l
  have hH_le : ∀ y, |M.HLevel θ l y| ≤ Cφ * (hA1.V_level θ l y) ^ ((1 : ℝ) / 2) := by
    intro y
    rw [← Real.sqrt_eq_rpow]
    cases l with
    | zero =>
      calc |M.HLevel θ 0 y| ≤ hA1.C5 * Real.sqrt (hA1.V_level θ 0 y) := hA1.H_zero_bound θ y
        _ ≤ Cφ * Real.sqrt (hA1.V_level θ 0 y) := by
            have h1 : hA1.C5 ≤ Cφ := by
              dsimp [Cφ]; exact le_mul_of_one_le_right hA1.C5_pos.le (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    | succ k =>
      have hV_le : hA1.V_level θ k y ≤ hA1.C5 * hA1.V_level θ (k + 1) y :=
        hA1.V_prev_le_V_level θ (k + 1) y (Nat.le_add_left 1 k)
      calc |M.HLevel θ (k + 1) y|
          ≤ hA1.C5 * Real.sqrt (hA1.V_level θ k y) :=
            hA1.H_level_bound θ (k + 1) y (Nat.le_add_left 1 k)
        _ ≤ hA1.C5 * Real.sqrt (hA1.C5 * hA1.V_level θ (k + 1) y) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_le) hA1.C5_pos.le
        _ = (hA1.C5 * Real.sqrt hA1.C5) * Real.sqrt (hA1.V_level θ (k + 1) y) := by
            rw [Real.sqrt_mul hA1.C5_pos.le]; ring
        _ ≤ Cφ * Real.sqrt (hA1.V_level θ (k + 1) y) := by
            have h2 : hA1.C5 * Real.sqrt hA1.C5 ≤ Cφ :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hA1.C5_pos.le
            exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hgeom_tl : ∀ (z : X) (n : ℕ),
      |markovOpFun ((M.KLevel θ l) ^ n) (M.HLevel θ l) z - ∫ y, M.HLevel θ l y ∂(M.piLevel θ l)| ≤
        Mr * Cφ * (hA1.V_level θ l z) ^ ((1 : ℝ) / 2) * ρr ^ n :=
    fun z n ↦ hgeom (hA1.doeblin_level θ l) (hA1.drift_level θ l) (hA1.invariant_KLevel θ l)
      (hA1.measurable_HLevel θ l) hCφ.le hH_le z n
  refine ⟨abs_poissonSol_le hρ0.le hρ1 hgeom_tl x,
    abs_markovOpFun_poissonSol_le hρ0.le hρ1 (hA1.measurable_HLevel θ l) hH_le
      (fun z n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ l) hr z n) hgeom_tl x⟩

end PoissonEquation

/-! ### 3. Spatial $\mathcal{D}$-Lipschitz Continuity of Poisson Solutions (Lemma A.1) -/

section LemmaA1

variable {X : Type*} [MeasurableSpace X]

/-- **Lemma A.1 (`\label{lem:pois_cont}`, Appendix A)**: under (A1)(1)–(2) and (A1)(13), for each
$r \in (0, 1]$ there exists $C > 0$ such that for all $(\theta, l, x, y) \in \mathbb{R} \times
\mathbb{N}_0 \times X^2$ and every measurable $\varphi : X \to \mathbb{R}$ satisfying
$|\varphi(u)| \le M_\varphi V_{\theta, l}(u)^r$ ($0 \le M_\varphi$) and
$|\varphi(u) - \varphi(v)| \le L_\varphi \mathcal{D}(u, v)$ ($0 \le L_\varphi$),
$$\max\left\{|\widehat{\varphi}_{\theta, l}(x) - \widehat{\varphi}_{\theta, l}(y)|,\,
|K_{\theta, l}(\widehat{\varphi}_{\theta, l})(x) -
K_{\theta, l}(\widehat{\varphi}_{\theta, l})(y)|\right\} \le
C (M_\varphi + L_\varphi) \mathcal{D}(x, y).$$ -/
theorem poissonSol_lipschitz_bound {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (θ : ℝ) (l : ℕ) (x y : X) (φ : X → ℝ) {Mφ Lφ : ℝ},
      0 ≤ Mφ → 0 ≤ Lφ → Measurable φ →
      (∀ u, |φ u| ≤ Mφ * (hA1.V_level θ l u) ^ r) →
      (∀ u v, |φ u - φ v| ≤ Lφ * hA1.D u v) →
      |poissonSol (M.KLevel θ l) (M.piLevel θ l) φ x -
          poissonSol (M.KLevel θ l) (M.piLevel θ l) φ y| ≤
        C * (Mφ + Lφ) * hA1.D x y ∧
      |markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x -
          markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) y| ≤
        C * (Mφ + Lφ) * hA1.D x y := by
  have hlam0 : 0 ≤ hA1.lam_level := (hA1.drift_level 0 0).lam_nonneg
  have hlam1 : hA1.lam_level < 1 := (hA1.drift_level 0 0).lam_lt_one
  have hb0 : 0 ≤ hA1.b_level := (hA1.drift_level 0 0).b_nonneg
  obtain ⟨Mr, hMr, ρr, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    uniform_rpow_geometric_ergodic hlam0 hlam1 hb0 hA1.eps_level_pos hA1.eps_level_lt_one hr
  set C_step : ℝ := hA1.C13 r * (Mr / (1 - ρr)) + 1
  have hC_step : 0 < C_step := by
    have : 0 ≤ hA1.C13 r * (Mr / (1 - ρr)) :=
      mul_nonneg (hA1.C13_pos r hr).le (div_nonneg hMr.le (sub_pos.mpr hρ1).le)
    linarith
  refine ⟨C_step, hC_step, ?_⟩
  intro θ l x y φ Mφ Lφ hMφ hLφ hφ_meas hφ_Vr hφ_lip
  have := hA1.isMarkovKernel_KLevel θ l
  have := hA1.isProbabilityMeasure_piLevel θ l
  have hgeom_tl : ∀ (z : X) (n : ℕ),
      |markovOpFun ((M.KLevel θ l) ^ n) φ z - ∫ u, φ u ∂(M.piLevel θ l)| ≤
        Mr * Mφ * (hA1.V_level θ l z) ^ r * ρr ^ n :=
    fun z n ↦ hgeom (hA1.doeblin_level θ l) (hA1.drift_level θ l) (hA1.invariant_KLevel θ l)
      hφ_meas hMφ hφ_Vr z n
  have hVr_int : ∀ z n, Integrable (fun u ↦ (hA1.V_level θ l u) ^ r) (((M.KLevel θ l) ^ n) z) :=
    fun z n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ l) hr z n
  -- Step-difference bound for `n ≥ 1`:
  -- `|S_{k+1}(x) - S_{k+1}(y)| ≤ C13(r) * Mr * Mφ * ρr^k * D(x, y)`
  have hstep_diff : ∀ k : ℕ,
      |(markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ x - ∫ u, φ u ∂(M.piLevel θ l)) -
        (markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ y - ∫ u, φ u ∂(M.piLevel θ l))| ≤
        hA1.C13 r * Mr * Mφ * ρr ^ k * hA1.D x y := by
    intro k
    have hpow : (M.KLevel θ l) ^ (k + 1) = ((M.KLevel θ l) ^ k) ∘ₖ (M.KLevel θ l) := by
      simpa only [pow_one] using Kernel.pow_add (M.KLevel θ l) k 1
    have hcomp_int : ∀ z, Integrable φ (((M.KLevel θ l) ^ (k + 1)) z) := fun z ↦
      ((hVr_int z (k + 1)).const_mul Mφ).mono' hφ_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hφ_Vr u)
    have hrew : ∀ z, markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ z =
        ∫ u, (markovOpFun ((M.KLevel θ l) ^ k) φ u - ∫ v, φ v ∂(M.piLevel θ l))
          ∂(M.KLevel θ l z) + ∫ v, φ v ∂(M.piLevel θ l) := by
      intro z
      have h1 : markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ z =
          ∫ u, markovOpFun ((M.KLevel θ l) ^ k) φ u ∂(M.KLevel θ l z) := by
        rw [markovOpFun_def, hpow]
        have hc := hcomp_int z
        rw [hpow] at hc
        exact Kernel.integral_comp hc
      have hVr1 : Integrable (fun u ↦ (hA1.V_level θ l u) ^ r) (M.KLevel θ l z) := by
        simpa [pow_one] using hVr_int z 1
      have hgk_int : Integrable (fun u ↦ markovOpFun ((M.KLevel θ l) ^ k) φ u)
          (M.KLevel θ l z) := by
        have hdom : Integrable (fun u ↦ |∫ v, φ v ∂(M.piLevel θ l)| +
            Mr * Mφ * (hA1.V_level θ l u) ^ r * ρr ^ k) (M.KLevel θ l z) :=
          (integrable_const _).add ((hVr1.const_mul (Mr * Mφ)).mul_const (ρr ^ k))
        refine hdom.mono' (hφ_meas.stronglyMeasurable.integral_kernel).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs]
        have hg := hgeom_tl u k
        linarith [abs_sub_abs_le_abs_sub (markovOpFun ((M.KLevel θ l) ^ k) φ u)
          (∫ v, φ v ∂(M.piLevel θ l))]
      rw [h1, integral_sub hgk_int (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_add_cancel]
    rw [sub_sub_sub_cancel_right, hrew x, hrew y, add_sub_add_right_eq_sub]
    by_cases hMφ0 : Mφ = 0
    · subst hMφ0
      have hzero : ∀ u, markovOpFun ((M.KLevel θ l) ^ k) φ u - ∫ v, φ v ∂(M.piLevel θ l) = 0 :=
        fun u ↦ by simpa using hgeom_tl u k
      simp [hzero]
    · have hMφ_pos : 0 < Mφ := lt_of_le_of_ne hMφ (Ne.symm hMφ0)
      set B : ℝ := Mr * Mφ * ρr ^ k
      have hB_pos : 0 < B := mul_pos (mul_pos hMr hMφ_pos) (pow_pos hρ0 k)
      let f_norm : X → ℝ := fun u ↦
        (markovOpFun ((M.KLevel θ l) ^ k) φ u - ∫ v, φ v ∂(M.piLevel θ l)) /
          (B * (hA1.V_level θ l u) ^ r)
      have hf_meas : Measurable f_norm :=
        ((hφ_meas.stronglyMeasurable.integral_kernel).measurable.sub measurable_const).div
          (measurable_const.mul ((hA1.drift_level θ l).measurable.pow_const r))
      have hf_le1 : ∀ u, |f_norm u| ≤ 1 := fun u ↦ by
        dsimp [f_norm]
        have hV_pos : 0 < (hA1.V_level θ l u) ^ r :=
          Real.rpow_pos_of_pos (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le u)) r
        rw [abs_div, abs_of_pos (mul_pos hB_pos hV_pos), div_le_one (mul_pos hB_pos hV_pos)]
        exact (hgeom_tl u k).trans_eq (by dsimp [B]; ring)
      have hrewrite : ∀ z,
          ∫ u, (markovOpFun ((M.KLevel θ l) ^ k) φ u - ∫ v, φ v ∂(M.piLevel θ l))
            ∂(M.KLevel θ l z) =
          B * ∫ u, f_norm u * (hA1.V_level θ l u) ^ r ∂(M.KLevel θ l z) := by
        intro z
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hV_pos : 0 < (hA1.V_level θ l u) ^ r :=
          Real.rpow_pos_of_pos (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le u)) r
        dsimp [f_norm]
        field_simp [hB_pos.ne', hV_pos.ne']
      rw [hrewrite x, hrewrite y, ← mul_sub, abs_mul, abs_of_pos hB_pos]
      calc B * |∫ u, f_norm u * (hA1.V_level θ l u) ^ r ∂(M.KLevel θ l x) -
              ∫ u, f_norm u * (hA1.V_level θ l u) ^ r ∂(M.KLevel θ l y)|
          ≤ B * (hA1.C13 r * hA1.D x y) :=
            mul_le_mul_of_nonneg_left
              (hA1.kernel_D_lip r hr θ l x y f_norm hf_meas hf_le1) hB_pos.le
        _ = hA1.C13 r * Mr * Mφ * ρr ^ k * hA1.D x y := by dsimp [B]; ring
  -- Sum over `k ≥ 0` for `K(φhat)`
  have hK_diff :
      |markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x -
        markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) y| ≤
      (hA1.C13 r * (Mr / (1 - ρr))) * Mφ * hA1.D x y := by
    rw [markovOpFun_poissonSol_eq_tsum_succ hρ0.le hρ1 hφ_meas hφ_Vr hVr_int hgeom_tl x,
      markovOpFun_poissonSol_eq_tsum_succ hρ0.le hρ1 hφ_meas hφ_Vr hVr_int hgeom_tl y]
    have hsx : Summable (fun k : ℕ ↦
        markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ x - ∫ u, φ u ∂(M.piLevel θ l)) :=
      (summable_poissonSol hρ0.le hρ1 hgeom_tl x).comp_injective (add_left_injective 1)
    have hsy : Summable (fun k : ℕ ↦
        markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ y - ∫ u, φ u ∂(M.piLevel θ l)) :=
      (summable_poissonSol hρ0.le hρ1 hgeom_tl y).comp_injective (add_left_injective 1)
    rw [← Summable.tsum_sub hsx hsy]
    have hdom : Summable (fun k : ℕ ↦ (hA1.C13 r * Mr * Mφ * hA1.D x y) * ρr ^ k) :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
    calc |∑' k : ℕ, ((markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ x - ∫ u, φ u ∂(M.piLevel θ l)) -
            (markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ y - ∫ u, φ u ∂(M.piLevel θ l)))|
        ≤ ∑' k : ℕ, |(markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ x - ∫ u, φ u ∂(M.piLevel θ l)) -
            (markovOpFun ((M.KLevel θ l) ^ (k + 1)) φ y - ∫ u, φ u ∂(M.piLevel θ l))| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsx.sub hsy).norm
      _ ≤ ∑' k : ℕ, (hA1.C13 r * Mr * Mφ * hA1.D x y) * ρr ^ k :=
          (hsx.sub hsy).norm.tsum_le_tsum
            (fun k ↦ (hstep_diff k).trans_eq (by ring))
            hdom
      _ = (hA1.C13 r * Mr * Mφ * hA1.D x y) * (1 - ρr)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]
      _ = (hA1.C13 r * (Mr / (1 - ρr))) * Mφ * hA1.D x y := by ring
  -- Combine `n = 0` and `n ≥ 1` for `φhat`
  have hhat_diff :
      |poissonSol (M.KLevel θ l) (M.piLevel θ l) φ x -
        poissonSol (M.KLevel θ l) (M.piLevel θ l) φ y| ≤
      C_step * (Mφ + Lφ) * hA1.D x y := by
    have hpeq_x := poissonSol_sub_markovOpFun_eq hρ0.le hρ1 hφ_meas hφ_Vr hVr_int hgeom_tl x
    have hpeq_y := poissonSol_sub_markovOpFun_eq hρ0.le hρ1 hφ_meas hφ_Vr hVr_int hgeom_tl y
    have hsplit : poissonSol (M.KLevel θ l) (M.piLevel θ l) φ x -
        poissonSol (M.KLevel θ l) (M.piLevel θ l) φ y =
        (φ x - φ y) +
          (markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x -
            markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) y) := by
      linarith
    rw [hsplit]
    have hA : 0 ≤ hA1.C13 r * (Mr / (1 - ρr)) :=
      mul_nonneg (hA1.C13_pos r hr).le (div_nonneg hMr.le (sub_pos.mpr hρ1).le)
    have hD : 0 ≤ hA1.D x y := hA1.D_nonneg x y
    calc |(φ x - φ y) +
            (markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x -
              markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) y)|
        ≤ |φ x - φ y| +
            |markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x -
              markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) y| :=
          abs_add_le _ _
      _ ≤ Lφ * hA1.D x y + (hA1.C13 r * (Mr / (1 - ρr))) * Mφ * hA1.D x y :=
          add_le_add (hφ_lip x y) hK_diff
      _ ≤ C_step * (Mφ + Lφ) * hA1.D x y := by
          dsimp [C_step]
          nlinarith [mul_nonneg hA hMφ, mul_nonneg hA hLφ, mul_nonneg hMφ hD, mul_nonneg hLφ hD]
  refine ⟨hhat_diff, hK_diff.trans ?_⟩
  have hA : 0 ≤ hA1.C13 r * (Mr / (1 - ρr)) :=
    mul_nonneg (hA1.C13_pos r hr).le (div_nonneg hMr.le (sub_pos.mpr hρ1).le)
  have hD : 0 ≤ hA1.D x y := hA1.D_nonneg x y
  dsimp [C_step]
  nlinarith [mul_nonneg hA hMφ, mul_nonneg hA hLφ, mul_nonneg hMφ hD, mul_nonneg hLφ hD]

end LemmaA1

end Papers.arxiv_2504_06603

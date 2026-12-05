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
public import Papers.arxiv_2504_06603.PoissonStability
public import Papers.arxiv_2504_06603.PoissonPerturbation

/-!
# Adjacent-Level and Parameter Perturbation Lemmas for Poisson Solutions (Lemmas A.2 and A.3)

Specialization of the general kernel-pair Poisson perturbation bound `poissonSol_perturb_general`
to adjacent approximation levels $l, l - 1$ and parameter pairs $\theta, \theta' \in \Theta$,
corresponding to Appendix A, Lemmas A.2 (`\label{lem:pois_perturb}`) and A.3
(`\label{lem:pois_cont_theta}`) of *Asymptotic Variance in the Central Limit Theorem for Multilevel
Markovian Stochastic Approximation* (`arXiv:2504.06603`):

1. **Unconditional adjacent-level perturbation (`poissonSol_perturb_level_unconditional`)**:
   retains the $n = 0$ function-difference contribution
   $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}$
   (`README.md#formalization-notes` Item 1).
2. **Lemma A.2 (`poissonSol_perturb_level`, `\label{lem:pois_perturb}`)**: recovers the
   $O(((M_\varphi + \Delta_\varphi + 1)\Delta_l^\beta + K_{\mathrm{diff}}) V_{\theta, l}^r)$ bound
   when $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r} = O(\Delta_l^\beta)$.
3. **Lemma A.3 (`poissonSol_holder_theta`, `\label{lem:pois_cont_theta}`)**: parameter-Hölder
   continuity in $\theta$ with exponent $\zeta \in (1/2, 1]$.

## Main declarations

* `Papers.«arxiv-2504.06603».poissonSol_perturb_level_unconditional`
* `Papers.«arxiv-2504.06603».poissonSol_perturb_level`
* `Papers.«arxiv-2504.06603».poissonSol_holder_theta`

## Source correspondence

* `main.tex`, Appendix A, Lemma A.2 (`\label{lem:pois_perturb}`):
  `poissonSol_perturb_level_unconditional`, `poissonSol_perturb_level`.
* `main.tex`, Appendix A, Lemma A.3 (`\label{lem:pois_cont_theta}`):
  `poissonSol_holder_theta`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

/-! ### 1. Adjacent-Level Poisson Perturbation Bounds (Lemma A.2) -/

section LemmaA2

variable {X : Type*} [MeasurableSpace X]

/-- Unconditional adjacent-level perturbation bound (refining Lemma A.2, `\label{lem:pois_perturb}`,
to include the $n = 0$ function-difference term $|\varphi_{\theta, l} -
\varphi_{\theta, l-1}|_{V_{\theta, l-1}^r}$): under (A1)(1)–(7), for each $r \in (0, 1]$ there
exists $C > 0$ such that for all $(\theta, l) \in \mathbb{R} \times \mathbb{N}$ ($l \ge 1$) and
all measurable $\varphi_l, \varphi_{l-1} : X \to \mathbb{R}$ with
$|\varphi_{l-1}(x)| \le M_\varphi V_{\theta, l-1}(x)^r$,
$|\varphi_l(x) - \varphi_{l-1}(x)| \le \Delta_\varphi V_{\theta, l-1}(x)^r$, and
$|K_\theta(\varphi_l - \varphi_{l-1})(x)| \le K_{\mathrm{diff}} V_{\theta, l-1}(x)^r$,
$$|\widehat{\varphi}_l(x) - \widehat{\varphi}_{l-1}(x)| \le
C \left((M_\varphi + \Delta_\varphi)\Delta_l^\beta + \Delta_\varphi + K_{\mathrm{diff}}\right)
V_{\theta, l}(x)^r$$
and
$$|K_{\theta, l}(\widehat{\varphi}_l)(x) - K_{\theta, l-1}(\widehat{\varphi}_{l-1})(x)| \le
C \left((M_\varphi + \Delta_\varphi)\Delta_l^\beta + K_{\mathrm{diff}}\right)
V_{\theta, l}(x)^r.$$ -/
theorem poissonSol_perturb_level_unconditional {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ r) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 r * (dyadicStep 0) ^ hA1.beta) :
    ∃ C > 0, ∀ (θ : ℝ) (l : ℕ), 1 ≤ l →
      ∀ (φ_fine φ_coarse : X → ℝ) {Mφ Δφ K_diff : ℝ},
        0 ≤ Mφ → 0 ≤ Δφ → 0 ≤ K_diff →
        Measurable φ_fine → Measurable φ_coarse →
        (∀ x, |φ_coarse x| ≤ Mφ * (hA1.V_level θ (l - 1) x) ^ r) →
        (∀ x, |φ_fine x - φ_coarse x| ≤ Δφ * (hA1.V_level θ (l - 1) x) ^ r) →
        (∀ x, |markovOpFun (M.K θ) (fun y ↦ φ_fine y - φ_coarse y) x| ≤
          K_diff * (hA1.V_level θ (l - 1) x) ^ r) →
        (∀ x, |poissonSol (M.KLevel θ l) (M.piLevel θ l) φ_fine x -
            poissonSol (M.KLevel θ (l - 1)) (M.piLevel θ (l - 1)) φ_coarse x| ≤
          C * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff) *
            (hA1.V_level θ l x) ^ r) ∧
        (∀ x, |markovOpFun (M.KLevel θ l)
              (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ_fine) x -
            markovOpFun (M.KLevel θ (l - 1))
              (poissonSol (M.KLevel θ (l - 1)) (M.piLevel θ (l - 1)) φ_coarse) x| ≤
          C * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + K_diff) *
            (hA1.V_level θ l x) ^ r) := by
  have hlam0 : 0 ≤ hA1.lam_level := (hA1.drift_level 0 0).lam_nonneg
  have hlam1 : hA1.lam_level < 1 := (hA1.drift_level 0 0).lam_lt_one
  have hb0 : 0 ≤ hA1.b_level := (hA1.drift_level 0 0).b_nonneg
  obtain ⟨Mr, hMr, ρr, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    uniform_rpow_geometric_ergodic hlam0 hlam1 hb0 hA1.eps_level_pos hA1.eps_level_lt_one hr
  set α : ℝ := max 1 (hA1.C5 ^ r)
  have hα : 1 ≤ α := le_max_left _ _
  set C₂_step : ℝ := hA1.b_level ^ r + 2
  have hC₂_step : 1 ≤ C₂_step := by
    have : 0 ≤ hA1.b_level ^ r := Real.rpow_nonneg hb0 r
    dsimp [C₂_step]; linarith
  set B_pi : ℝ := (1 + hA1.b_level ^ r) / (1 - hA1.lam_level ^ r) + 1
  set C_base : ℝ := perturbConst Mr Mr ρr ρr α B_pi
  have hC_base_pos : 0 < C_base := by
    dsimp [C_base]
    rw [perturbConst_def]
    have hlam_lt : hA1.lam_level ^ r < 1 := Real.rpow_lt_one hlam0 hlam1 hr.1
    have hbr0 : 0 ≤ hA1.b_level ^ r := Real.rpow_nonneg hb0 r
    have hB0 : 0 ≤ B_pi :=
      add_nonneg (div_nonneg (by linarith) (sub_pos.mpr hlam_lt).le) zero_le_one
    have hpos : 0 < α * (1 + B_pi) + 1 := by nlinarith
    have hle : α * (1 + B_pi) + 1 ≤
        max (Mr * Mr * α * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (max ρr ρr) ^ k) +
          Mr * α / (1 - ρr) + Mr * α / (1 - ρr))
          (α * (1 + B_pi) + 1) := le_max_right _ _
    linarith
  set C_Kref : ℝ := hA1.C6 r * (2 : ℝ) ^ hA1.beta
  have hC_Kref : 0 ≤ C_Kref := mul_nonneg (hA1.C6_pos r hr).le (Real.rpow_nonneg zero_le_two _)
  set C_K : ℝ := α * hA1.C6 r + C_Kref * α
  set C_pi : ℝ := hA1.C5 ^ r * hA1.C7 r * (1 + (2 : ℝ) ^ hA1.beta)
  set C_mult : ℝ := max 1 (max (C_K + C_pi + C_Kref) (1 + C_Kref))
  refine ⟨C_base * C_mult, mul_pos hC_base_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro θ l hl φ_fine φ_coarse Mφ Δφ K_diff hMφ hΔφ hK_diff hφf_meas hφc_meas hφc_le
    hdiff_le hK_diff_le
  have := hA1.isMarkovKernel_KLevel θ l
  have := hA1.isMarkovKernel_KLevel θ (l - 1)
  have := hA1.isMarkovKernel_K θ
  have := hA1.isProbabilityMeasure_piLevel θ l
  have := hA1.isProbabilityMeasure_piLevel θ (l - 1)
  have := hA1.isProbabilityMeasure_pi θ
  let W₁ : X → ℝ := fun x ↦ (hA1.V_level θ l x) ^ r
  let W₂ : X → ℝ := fun x ↦ (hA1.V_level θ (l - 1) x) ^ r
  have hW₁_meas : Measurable W₁ := (hA1.drift_level θ l).measurable.pow_const r
  have hW₂_meas : Measurable W₂ := (hA1.drift_level θ (l - 1)).measurable.pow_const r
  have hW₁_ge1 : ∀ x, 1 ≤ W₁ x := fun x ↦
    Real.one_le_rpow ((hA1.drift_level θ l).one_le x) hr.1.le
  have hW₂_ge1 : ∀ x, 1 ≤ W₂ x := fun x ↦
    Real.one_le_rpow ((hA1.drift_level θ (l - 1)).one_le x) hr.1.le
  have hW₂_le : ∀ x, W₂ x ≤ α * W₁ x := fun x ↦ by
    have hV0 : 0 ≤ hA1.V_level θ (l - 1) x :=
      (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le x)).le
    calc W₂ x ≤ (hA1.C5 * hA1.V_level θ l x) ^ r :=
          Real.rpow_le_rpow hV0 (hA1.V_prev_le_V_level θ l x hl) hr.1.le
      _ = hA1.C5 ^ r * W₁ x :=
          Real.mul_rpow hA1.C5_pos.le
            (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le
      _ ≤ α * W₁ x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_lt_one.trans_le (hW₁_ge1 x)).le
  have hW₁_pow_int : ∀ x n, Integrable W₁ ((M.KLevel θ l ^ n) x) :=
    fun x n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ l) hr x n
  have hW₂_pow_int : ∀ x n, Integrable W₂ ((M.KLevel θ (l - 1) ^ n) x) :=
    fun x n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ (l - 1)) hr x n
  have hW₁_Kl : ∀ x, Integrable W₁ (M.KLevel θ l x) := fun x ↦ by
    simpa [pow_one] using hW₁_pow_int x 1
  have hW₂_Kprev : ∀ x, Integrable W₂ (M.KLevel θ (l - 1) x) := fun x ↦ by
    simpa [pow_one] using hW₂_pow_int x 1
  have hW₂_Kref : ∀ x, Integrable W₂ (M.K θ x) := fun x ↦ by
    have hex1 : Integrable (fun y ↦ (hA1.V_exact θ y) ^ r) (M.K θ x) := by
      simpa [pow_one] using integrable_rpow_pow_kernel (hA1.drift_exact θ) hr x 1
    refine (hex1.const_mul (hA1.C5 ^ r)).mono' hW₂_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 y)).le]
    have hV0 : 0 ≤ hA1.V_level θ (l - 1) y :=
      (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le y)).le
    calc W₂ y ≤ (hA1.C5 * hA1.V_exact θ y) ^ r :=
          Real.rpow_le_rpow hV0 (hA1.V_level_le_V_exact θ (l - 1) y) hr.1.le
      _ = hA1.C5 ^ r * (hA1.V_exact θ y) ^ r :=
          Real.mul_rpow hA1.C5_pos.le (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le y)).le
  obtain ⟨hW₁_pi₁, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ l) hr (hA1.invariant_KLevel θ l)
  obtain ⟨hW₂_pi₂, hW₂_pi₂_le⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ (l - 1)) hr (hA1.invariant_KLevel θ (l - 1))
  have hW₂_bdd : BddAbove (Set.range fun x ↦
      weightedTVDist W₂ (M.KLevel θ (l - 1) x) (M.K θ x) / W₂ x) :=
    bddAbove_level_exact_conv hA1 hr hV_exact_le θ (l - 1)
  have hW₁_bdd : BddAbove (Set.range fun x ↦
      weightedTVDist W₁ (M.KLevel θ l x) (M.K θ x) / W₁ x) :=
    bddAbove_level_exact_conv hA1 hr hV_exact_le θ l
  have hdyadic_prev : (dyadicStep (l - 1)) ^ hA1.beta =
      (2 : ℝ) ^ hA1.beta * (dyadicStep l) ^ hA1.beta := by
    have hstep_eq : dyadicStep (l - 1) = 2 * dyadicStep l := by
      rw [dyadicStep_def, dyadicStep_def]
      have hexp : -((l - 1 : ℕ) : ℤ) = 1 + -(l : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_one]
    rw [hstep_eq, Real.mul_rpow (by norm_num) (dyadicStep_pos l).le]
  have hKref_norm : kernelWeightedNorm W₂ (M.KLevel θ (l - 1)) (M.K θ) ≤
      C_Kref * (dyadicStep l) ^ hA1.beta := by
    have hprev : kernelWeightedNorm W₂ (M.KLevel θ (l - 1)) (M.K θ) ≤
        hA1.C6 r * (dyadicStep (l - 1)) ^ hA1.beta := by
      rcases Nat.eq_zero_or_pos (l - 1) with hl0 | hlpos
      · dsimp [W₂]
        rw [hl0]
        exact hK0_conv θ
      · exact hA1.kernel_level_conv r hr θ (l - 1) hlpos
    calc kernelWeightedNorm W₂ (M.KLevel θ (l - 1)) (M.K θ)
        ≤ hA1.C6 r * (dyadicStep (l - 1)) ^ hA1.beta := hprev
      _ = C_Kref * (dyadicStep l) ^ hA1.beta := by dsimp [C_Kref]; rw [hdyadic_prev]; ring
  have hK_tv : ∀ y, weightedTVDist W₂ (M.KLevel θ l y) (M.KLevel θ (l - 1) y) ≤
      (C_K * (dyadicStep l) ^ hA1.beta) * W₁ y := by
    intro y
    have hW₁_Kref : Integrable W₁ (M.K θ y) := by
      have hex1 : Integrable (fun u ↦ (hA1.V_exact θ u) ^ r) (M.K θ y) := by
        simpa [pow_one] using integrable_rpow_pow_kernel (hA1.drift_exact θ) hr y 1
      refine (hex1.const_mul (hA1.C5 ^ r)).mono' hW₁_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₁_ge1 u)).le]
      have hV0 : 0 ≤ hA1.V_level θ l u := (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le u)).le
      calc W₁ u ≤ (hA1.C5 * hA1.V_exact θ u) ^ r :=
            Real.rpow_le_rpow hV0 (hA1.V_level_le_V_exact θ l u) hr.1.le
        _ = hA1.C5 ^ r * (hA1.V_exact θ u) ^ r :=
            Real.mul_rpow hA1.C5_pos.le (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le
    have hW₂_Kl : Integrable W₂ (M.KLevel θ l y) :=
      ((hW₁_Kl y).const_mul α).mono' hW₂_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
          exact hW₂_le u)
    have htri := weightedTVDist_triangle hW₂_Kl (hW₂_Kref y) (hW₂_Kprev y)
    have h1 : weightedTVDist W₂ (M.KLevel θ l y) (M.K θ y) ≤
        α * (hA1.C6 r * (dyadicStep l) ^ hA1.beta * W₁ y) := by
      have hcomp := weightedTVDist_le_mul_of_le_mul (zero_le_one.trans hα)
        hW₂_Kl (hW₂_Kref y) (hW₁_Kl y) hW₁_Kref hW₂_le
      have hKl_y : weightedTVDist W₁ (M.KLevel θ l y) (M.K θ y) ≤
          hA1.C6 r * (dyadicStep l) ^ hA1.beta * W₁ y :=
        ((div_le_iff₀ (zero_lt_one.trans_le (hW₁_ge1 y))).mp (le_ciSup hW₁_bdd y)).trans
          (mul_le_mul_of_nonneg_right (hA1.kernel_level_conv r hr θ l hl)
            (zero_lt_one.trans_le (hW₁_ge1 y)).le)
      exact hcomp.trans (mul_le_mul_of_nonneg_left hKl_y (zero_le_one.trans hα))
    have h2 : weightedTVDist W₂ (M.K θ y) (M.KLevel θ (l - 1) y) ≤
        C_Kref * (dyadicStep l) ^ hA1.beta * (α * W₁ y) := by
      rw [weightedTVDist_symm]
      have hKprev_y : weightedTVDist W₂ (M.KLevel θ (l - 1) y) (M.K θ y) ≤
          C_Kref * (dyadicStep l) ^ hA1.beta * W₂ y :=
        ((div_le_iff₀ (zero_lt_one.trans_le (hW₂_ge1 y))).mp (le_ciSup hW₂_bdd y)).trans
          (mul_le_mul_of_nonneg_right hKref_norm (zero_lt_one.trans_le (hW₂_ge1 y)).le)
      exact hKprev_y.trans (mul_le_mul_of_nonneg_left (hW₂_le y)
        (mul_nonneg hC_Kref (Real.rpow_nonneg (dyadicStep_pos l).le _)))
    calc weightedTVDist W₂ (M.KLevel θ l y) (M.KLevel θ (l - 1) y)
        ≤ weightedTVDist W₂ (M.KLevel θ l y) (M.K θ y) +
            weightedTVDist W₂ (M.K θ y) (M.KLevel θ (l - 1) y) := htri
      _ ≤ α * (hA1.C6 r * (dyadicStep l) ^ hA1.beta * W₁ y) +
            C_Kref * (dyadicStep l) ^ hA1.beta * (α * W₁ y) := add_le_add h1 h2
      _ = (C_K * (dyadicStep l) ^ hA1.beta) * W₁ y := by dsimp [C_K]; ring
  have hpi_dist : weightedTVDist W₂ (M.piLevel θ (l - 1)) (M.piLevel θ l) ≤
      C_pi * (dyadicStep l) ^ hA1.beta := by
    let Wex : X → ℝ := fun u ↦ (hA1.V_exact θ u) ^ r
    have hC5r0 : 0 ≤ hA1.C5 ^ r := Real.rpow_nonneg hA1.C5_pos.le r
    obtain ⟨hWex_pi, _⟩ :=
      rpow_invariant_integrable_and_le (hA1.drift_exact θ) hr (hA1.invariant_K θ)
    have hWex_pil : Integrable Wex (M.piLevel θ l) :=
      (hW₁_pi₁.const_mul (hA1.C5 ^ r)).mono'
        ((hA1.drift_exact θ).measurable.pow_const r).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg
            (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le r)]
          have hV0 : 0 ≤ hA1.V_exact θ u := (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le
          calc Wex u ≤ (hA1.C5 * hA1.V_level θ l u) ^ r :=
                Real.rpow_le_rpow hV0 (hV_exact_le θ l u) hr.1.le
            _ = hA1.C5 ^ r * W₁ u :=
                Real.mul_rpow hA1.C5_pos.le
                  (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le u)).le)
    have hWex_piprev : Integrable Wex (M.piLevel θ (l - 1)) :=
      (hW₂_pi₂.const_mul (hA1.C5 ^ r)).mono'
        ((hA1.drift_exact θ).measurable.pow_const r).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg
            (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le r)]
          have hV0 : 0 ≤ hA1.V_exact θ u := (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le
          calc Wex u ≤ (hA1.C5 * hA1.V_level θ (l - 1) u) ^ r :=
                Real.rpow_le_rpow hV0 (hV_exact_le θ (l - 1) u) hr.1.le
            _ = hA1.C5 ^ r * W₂ u :=
                Real.mul_rpow hA1.C5_pos.le
                  (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le u)).le)
    have hW₂_pi : Integrable W₂ (M.pi θ) :=
      (hWex_pi.const_mul (hA1.C5 ^ r)).mono' hW₂_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
          have hV0 : 0 ≤ hA1.V_level θ (l - 1) u :=
            (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le u)).le
          calc W₂ u ≤ (hA1.C5 * hA1.V_exact θ u) ^ r :=
                Real.rpow_le_rpow hV0 (hA1.V_level_le_V_exact θ (l - 1) u) hr.1.le
            _ = hA1.C5 ^ r * Wex u :=
                Real.mul_rpow hA1.C5_pos.le
                  (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le)
    have hW₂_pil : Integrable W₂ (M.piLevel θ l) :=
      (hW₁_pi₁.const_mul α).mono' hW₂_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
          exact hW₂_le u)
    have hW₂_le_ex : ∀ u, W₂ u ≤ hA1.C5 ^ r * Wex u := fun u ↦ by
      have hV0 : 0 ≤ hA1.V_level θ (l - 1) u :=
        (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le u)).le
      calc W₂ u ≤ (hA1.C5 * hA1.V_exact θ u) ^ r :=
            Real.rpow_le_rpow hV0 (hA1.V_level_le_V_exact θ (l - 1) u) hr.1.le
        _ = hA1.C5 ^ r * Wex u :=
            Real.mul_rpow hA1.C5_pos.le (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le
    have htri := weightedTVDist_triangle hW₂_pi₂ hW₂_pi hW₂_pil
    have h1 := weightedTVDist_le_mul_of_le_mul hC5r0
      hW₂_pi₂ hW₂_pi hWex_piprev hWex_pi hW₂_le_ex
    have h2 : weightedTVDist W₂ (M.pi θ) (M.piLevel θ l) ≤
        hA1.C5 ^ r * weightedTVDist Wex (M.piLevel θ l) (M.pi θ) := by
      rw [weightedTVDist_symm]
      exact weightedTVDist_le_mul_of_le_mul hC5r0
        hW₂_pil hW₂_pi hWex_pil hWex_pi hW₂_le_ex
    have h1' := h1.trans (mul_le_mul_of_nonneg_left (hA1.pi_level_conv r hr θ (l - 1)) hC5r0)
    have h2' := h2.trans (mul_le_mul_of_nonneg_left (hA1.pi_level_conv r hr θ l) hC5r0)
    calc weightedTVDist W₂ (M.piLevel θ (l - 1)) (M.piLevel θ l)
        ≤ weightedTVDist W₂ (M.piLevel θ (l - 1)) (M.pi θ) +
            weightedTVDist W₂ (M.pi θ) (M.piLevel θ l) := htri
      _ ≤ hA1.C5 ^ r * (hA1.C7 r * (dyadicStep (l - 1)) ^ hA1.beta) +
            hA1.C5 ^ r * (hA1.C7 r * (dyadicStep l) ^ hA1.beta) := add_le_add h1' h2'
      _ = C_pi * (dyadicStep l) ^ hA1.beta := by dsimp [C_pi]; rw [hdyadic_prev]; ring
  have hφf_le : ∀ y, |φ_fine y| ≤ (Mφ + Δφ) * W₂ y := fun y ↦ by
    calc |φ_fine y| = |φ_coarse y + (φ_fine y - φ_coarse y)| := by ring_nf
      _ ≤ |φ_coarse y| + |φ_fine y - φ_coarse y| := abs_add_le _ _
      _ ≤ Mφ * W₂ y + Δφ * W₂ y := add_le_add (hφc_le y) (hdiff_le y)
      _ = (Mφ + Δφ) * W₂ y := by ring
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hC_K_nn : 0 ≤ C_K := by
    have := (hA1.C6_pos r hr).le
    dsimp [C_K]; positivity
  have hC_pi_nn : 0 ≤ C_pi := by
    have := Real.rpow_nonneg hA1.C5_pos.le r
    have := (hA1.C7_pos r hr).le
    have := Real.rpow_nonneg zero_le_two hA1.beta
    dsimp [C_pi]; positivity
  obtain ⟨hgen1, hgen2⟩ := poissonSol_perturb_general
    (hA1.invariant_KLevel θ l) (hA1.invariant_KLevel θ (l - 1))
    hW₁_meas hW₂_meas hW₁_ge1 hW₂_ge1 hα hW₂_le hC₂_step
    (rpow_integral_le_of_drift (hA1.drift_level θ (l - 1)) hr)
    hW₂_pi₂_le hMr hMr hρ0.le hρ1 hρ0.le hρ1
    hW₁_pow_int hW₂_pow_int hW₂_Kref hW₁_pi₁ hW₂_pi₂ hW₂_bdd
    (fun {ψ} hψ {Cψ} hCψ hle z n ↦ hgeom (hA1.doeblin_level θ l) (hA1.drift_level θ l)
      (hA1.invariant_KLevel θ l) hψ hCψ hle z n)
    (fun {ψ} hψ {Cψ} hCψ hle z n ↦ hgeom (hA1.doeblin_level θ (l - 1)) (hA1.drift_level θ (l - 1))
      (hA1.invariant_KLevel θ (l - 1)) hψ hCψ hle z n)
    hφf_meas hφc_meas (add_nonneg hMφ hΔφ) hΔφ
    (mul_nonneg hC_K_nn hdy_nn) (mul_nonneg hC_Kref hdy_nn)
    (mul_nonneg hC_pi_nn hdy_nn) hK_diff
    hφf_le hdiff_le hK_tv hKref_norm hpi_dist hK_diff_le
  have hC_Kpi_le : C_K + C_pi + C_Kref ≤ C_mult :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h1_le_mult : 1 ≤ C_mult := le_max_left _ _
  have hC_Kref_nn : 0 ≤ C_Kref := hC_Kref
  refine ⟨fun x ↦ (hgen1 x).trans ?_, fun x ↦ (hgen2 x).trans ?_⟩
  · have hW1_nn : 0 ≤ W₁ x := (zero_lt_one.trans_le (hW₁_ge1 x)).le
    have hinner :
        (Mφ + Δφ) * (C_K * (dyadicStep l) ^ hA1.beta + C_pi * (dyadicStep l) ^ hA1.beta) +
          Δφ + (Δφ * (C_Kref * (dyadicStep l) ^ hA1.beta) + K_diff) ≤
        C_mult * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff) := by
      have hterm1 : 0 ≤ Mφ * (dyadicStep l) ^ hA1.beta := mul_nonneg hMφ hdy_nn
      have hterm2 : 0 ≤ Δφ * (dyadicStep l) ^ hA1.beta := mul_nonneg hΔφ hdy_nn
      nlinarith
    calc C_base *
            ((Mφ + Δφ) * (C_K * (dyadicStep l) ^ hA1.beta + C_pi * (dyadicStep l) ^ hA1.beta) +
              Δφ + (Δφ * (C_Kref * (dyadicStep l) ^ hA1.beta) + K_diff)) * W₁ x
        ≤ C_base * (C_mult * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff)) * W₁ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner hC_base_pos.le) hW1_nn
      _ = (C_base * C_mult) *
            ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff) * W₁ x := by ring
  · have hW1_nn : 0 ≤ W₁ x := (zero_lt_one.trans_le (hW₁_ge1 x)).le
    have hinner :
        (Mφ + Δφ) * (C_K * (dyadicStep l) ^ hA1.beta + C_pi * (dyadicStep l) ^ hA1.beta) +
          Δφ * (C_Kref * (dyadicStep l) ^ hA1.beta) + K_diff ≤
        C_mult * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + K_diff) := by
      have hterm1 : 0 ≤ Mφ * (dyadicStep l) ^ hA1.beta := mul_nonneg hMφ hdy_nn
      have hterm2 : 0 ≤ Δφ * (dyadicStep l) ^ hA1.beta := mul_nonneg hΔφ hdy_nn
      nlinarith
    calc C_base *
            ((Mφ + Δφ) * (C_K * (dyadicStep l) ^ hA1.beta + C_pi * (dyadicStep l) ^ hA1.beta) +
              Δφ * (C_Kref * (dyadicStep l) ^ hA1.beta) + K_diff) * W₁ x
        ≤ C_base * (C_mult * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + K_diff)) * W₁ x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner hC_base_pos.le) hW1_nn
      _ = (C_base * C_mult) *
            ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + K_diff) * W₁ x := by ring

/-- **Lemma A.2 (`\label{lem:pois_perturb}`, Appendix A)**: under (A1)(1)–(8) and the level-rate
condition $|\varphi_{\theta, l} - \varphi_{\theta, l-1}|_{V_{\theta, l-1}^r} \le C_{\mathrm{diff}}
\Delta_l^\beta$ (which absorbs the $n =
0$ summand of $T_3$; see `README.md#formalization-notes` Item 1),
$$\max\left\{|\widehat{\varphi}_{\theta, l} - \widehat{\varphi}_{\theta, l-1}|_{V_{\theta, l}^r},\,
|K_{\theta, l}(\widehat{\varphi}_{\theta, l}) -
K_{\theta, l-1}(\widehat{\varphi}_{\theta, l-1})|_{V_{\theta, l}^r}\right\} \le
C \left((M_\varphi + \Delta_\varphi + 1)\Delta_l^\beta + K_{\mathrm{diff}}\right).$$ -/
theorem poissonSol_perturb_level {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ r) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 r * (dyadicStep 0) ^ hA1.beta)
    {C_diff : ℝ} (hC_diff : 0 ≤ C_diff) :
    ∃ C > 0, ∀ (θ : ℝ) (l : ℕ), 1 ≤ l →
      ∀ (φ_fine φ_coarse : X → ℝ) {Mφ Δφ K_diff : ℝ},
        0 ≤ Mφ → 0 ≤ Δφ → 0 ≤ K_diff →
        Δφ ≤ C_diff * (dyadicStep l) ^ hA1.beta →
        Measurable φ_fine → Measurable φ_coarse →
        (∀ x, |φ_coarse x| ≤ Mφ * (hA1.V_level θ (l - 1) x) ^ r) →
        (∀ x, |φ_fine x - φ_coarse x| ≤ Δφ * (hA1.V_level θ (l - 1) x) ^ r) →
        (∀ x, |markovOpFun (M.K θ) (fun y ↦ φ_fine y - φ_coarse y) x| ≤
          K_diff * (hA1.V_level θ (l - 1) x) ^ r) →
        (∀ x, |poissonSol (M.KLevel θ l) (M.piLevel θ l) φ_fine x -
            poissonSol (M.KLevel θ (l - 1)) (M.piLevel θ (l - 1)) φ_coarse x| ≤
          C * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) *
            (hA1.V_level θ l x) ^ r) ∧
        (∀ x, |markovOpFun (M.KLevel θ l)
              (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ_fine) x -
            markovOpFun (M.KLevel θ (l - 1))
              (poissonSol (M.KLevel θ (l - 1)) (M.piLevel θ (l - 1)) φ_coarse) x| ≤
          C * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) *
            (hA1.V_level θ l x) ^ r) := by
  obtain ⟨C₀, hC₀, huncond⟩ :=
    poissonSol_perturb_level_unconditional hA1 hr hV_exact_le hK0_conv
  refine ⟨C₀ * (1 + C_diff), mul_pos hC₀ (by linarith), ?_⟩
  intro θ l hl φ_fine φ_coarse Mφ Δφ K_diff hMφ hΔφ hK_diff hΔφ_rate hφf_meas hφc_meas
    hφc_le hdiff_le hK_diff_le
  obtain ⟨h1, h2⟩ := huncond θ l hl φ_fine φ_coarse hMφ hΔφ hK_diff hφf_meas hφc_meas
    hφc_le hdiff_le hK_diff_le
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hW_nn : ∀ x, 0 ≤ (hA1.V_level θ l x) ^ r := fun x ↦
    Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le r
  refine ⟨fun x ↦ (h1 x).trans ?_, fun x ↦ (h2 x).trans ?_⟩
  · have hinner :
        (Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff ≤
        (1 + C_diff) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) := by
      have hterm : 0 ≤ (Mφ + Δφ) * (dyadicStep l) ^ hA1.beta :=
        mul_nonneg (add_nonneg hMφ hΔφ) hdy_nn
      calc (Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff
          ≤ (Mφ + Δφ) * (dyadicStep l) ^ hA1.beta +
              C_diff * (dyadicStep l) ^ hA1.beta + K_diff := by linarith
        _ ≤ (1 + C_diff) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) := by
            nlinarith
    calc C₀ * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + Δφ + K_diff) *
            (hA1.V_level θ l x) ^ r
        ≤ C₀ * ((1 + C_diff) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff)) *
            (hA1.V_level θ l x) ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hC₀.le) (hW_nn x)
      _ = (C₀ * (1 + C_diff)) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) *
            (hA1.V_level θ l x) ^ r := by ring
  · have hinner :
        (Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + K_diff ≤
        (1 + C_diff) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) := by
      have hterm : 0 ≤ (Mφ + Δφ) * (dyadicStep l) ^ hA1.beta :=
        mul_nonneg (add_nonneg hMφ hΔφ) hdy_nn
      nlinarith
    calc C₀ * ((Mφ + Δφ) * (dyadicStep l) ^ hA1.beta + K_diff) *
            (hA1.V_level θ l x) ^ r
        ≤ C₀ * ((1 + C_diff) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff)) *
            (hA1.V_level θ l x) ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hC₀.le) (hW_nn x)
      _ = (C₀ * (1 + C_diff)) * ((Mφ + Δφ + 1) * (dyadicStep l) ^ hA1.beta + K_diff) *
            (hA1.V_level θ l x) ^ r := by ring

end LemmaA2

/-! ### 2. Parameter Hölder Continuity of Poisson Solutions (Lemma A.3) -/

section LemmaA3

variable {X : Type*} [MeasurableSpace X]

/-- **Lemma A.3 (`\label{lem:pois_cont_theta}`, Appendix A)**: under (A1)(1)–(2) and (A1)(12), for
each $r \in (0, 1]$ there exists $C > 0$ such that for all $(\theta, \theta', l) \in \mathbb{R}^2
\times \mathbb{N}_0$ and every measurable $\varphi : X \to \mathbb{R}$ satisfying
$|\varphi(x)| \le M_\varphi V_{\theta, l}(x)^r$ ($0 \le M_\varphi$),
$$\max\left\{|\widehat{\varphi}_{\theta, l}(x) - \widehat{\varphi}_{\theta', l}(x)|,\,
|K_{\theta, l}(\widehat{\varphi}_{\theta, l})(x) -
K_{\theta', l}(\widehat{\varphi}_{\theta', l})(x)|\right\} \le
C M_\varphi |\theta - \theta'|^\zeta V_{\theta, l}(x)^r.$$ -/
theorem poissonSol_holder_theta {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {CV : ℝ} (hCV : 1 ≤ CV)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ CV * hA1.V_level θ' l x) :
    ∃ C > 0, ∀ (θ θ' : ℝ) (l : ℕ) (φ : X → ℝ) {Mφ : ℝ},
      0 ≤ Mφ → Measurable φ →
      (∀ x, |φ x| ≤ Mφ * (hA1.V_level θ l x) ^ r) →
      (∀ x, |poissonSol (M.KLevel θ l) (M.piLevel θ l) φ x -
          poissonSol (M.KLevel θ' l) (M.piLevel θ' l) φ x| ≤
        C * Mφ * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ r) ∧
      (∀ x, |markovOpFun (M.KLevel θ l)
            (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x -
          markovOpFun (M.KLevel θ' l)
            (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) φ) x| ≤
        C * Mφ * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ r) := by
  have hlam0 : 0 ≤ hA1.lam_level := (hA1.drift_level 0 0).lam_nonneg
  have hlam1 : hA1.lam_level < 1 := (hA1.drift_level 0 0).lam_lt_one
  have hb0 : 0 ≤ hA1.b_level := (hA1.drift_level 0 0).b_nonneg
  obtain ⟨Mr, hMr, ρr, ⟨hρ0, hρ1⟩, hgeom⟩ :=
    uniform_rpow_geometric_ergodic hlam0 hlam1 hb0 hA1.eps_level_pos hA1.eps_level_lt_one hr
  set α : ℝ := max 1 (CV ^ r)
  have hα : 1 ≤ α := le_max_left _ _
  set C₂_step : ℝ := hA1.b_level ^ r + 2
  have hC₂_step : 1 ≤ C₂_step := by
    have : 0 ≤ hA1.b_level ^ r := Real.rpow_nonneg hb0 r
    dsimp [C₂_step]; linarith
  set B_pi : ℝ := (1 + hA1.b_level ^ r) / (1 - hA1.lam_level ^ r) + 1
  set C_base : ℝ := perturbConst Mr Mr ρr ρr α B_pi
  have hC_base_pos : 0 < C_base := by
    dsimp [C_base]
    rw [perturbConst_def]
    have hlam_lt : hA1.lam_level ^ r < 1 := Real.rpow_lt_one hlam0 hlam1 hr.1
    have hbr0 : 0 ≤ hA1.b_level ^ r := Real.rpow_nonneg hb0 r
    have hB0 : 0 ≤ B_pi :=
      add_nonneg (div_nonneg (by linarith) (sub_pos.mpr hlam_lt).le) zero_le_one
    have hpos : 0 < α * (1 + B_pi) + 1 := by nlinarith
    have hle : α * (1 + B_pi) + 1 ≤
        max (Mr * Mr * α * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (max ρr ρr) ^ k) +
          Mr * α / (1 - ρr) + Mr * α / (1 - ρr))
          (α * (1 + B_pi) + 1) := le_max_right _ _
    linarith
  set C_theta : ℝ := C_base * (hA1.C12 r * (α + 1)) * α
  refine ⟨C_theta, mul_pos (mul_pos hC_base_pos (mul_pos (hA1.C12_pos r hr) (by linarith)))
    (zero_lt_one.trans_le hα), ?_⟩
  intro θ θ' l φ Mφ hMφ hφ_meas hφ_le
  have := hA1.isMarkovKernel_KLevel θ l
  have := hA1.isMarkovKernel_KLevel θ' l
  have := hA1.isProbabilityMeasure_piLevel θ l
  have := hA1.isProbabilityMeasure_piLevel θ' l
  let W₁ : X → ℝ := fun x ↦ (hA1.V_level θ' l x) ^ r
  let W₂ : X → ℝ := fun x ↦ (hA1.V_level θ l x) ^ r
  have hW₁_meas : Measurable W₁ := (hA1.drift_level θ' l).measurable.pow_const r
  have hW₂_meas : Measurable W₂ := (hA1.drift_level θ l).measurable.pow_const r
  have hW₁_ge1 : ∀ x, 1 ≤ W₁ x := fun x ↦
    Real.one_le_rpow ((hA1.drift_level θ' l).one_le x) hr.1.le
  have hW₂_ge1 : ∀ x, 1 ≤ W₂ x := fun x ↦
    Real.one_le_rpow ((hA1.drift_level θ l).one_le x) hr.1.le
  have hW₂_le_W₁ : ∀ x, W₂ x ≤ α * W₁ x := fun x ↦ by
    have hV0 : 0 ≤ hA1.V_level θ l x :=
      (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le
    calc W₂ x ≤ (CV * hA1.V_level θ' l x) ^ r :=
          Real.rpow_le_rpow hV0 (hV_theta θ θ' l x) hr.1.le
      _ = CV ^ r * W₁ x :=
          Real.mul_rpow (zero_le_one.trans hCV)
            (zero_lt_one.trans_le ((hA1.drift_level θ' l).one_le x)).le
      _ ≤ α * W₁ x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (zero_lt_one.trans_le (hW₁_ge1 x)).le
  have hW₁_le_W₂ : ∀ x, W₁ x ≤ α * W₂ x := fun x ↦ by
    have hV0 : 0 ≤ hA1.V_level θ' l x :=
      (zero_lt_one.trans_le ((hA1.drift_level θ' l).one_le x)).le
    calc W₁ x ≤ (CV * hA1.V_level θ l x) ^ r :=
          Real.rpow_le_rpow hV0 (hV_theta θ' θ l x) hr.1.le
      _ = CV ^ r * W₂ x :=
          Real.mul_rpow (zero_le_one.trans hCV)
            (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le
      _ ≤ α * W₂ x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (zero_lt_one.trans_le (hW₂_ge1 x)).le
  have hW₁_pow_int : ∀ x n, Integrable W₁ ((M.KLevel θ' l ^ n) x) :=
    fun x n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ' l) hr x n
  have hW₂_pow_int : ∀ x n, Integrable W₂ ((M.KLevel θ l ^ n) x) :=
    fun x n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ l) hr x n
  have hW₁_K1 : ∀ x, Integrable W₁ (M.KLevel θ' l x) := fun x ↦ by
    simpa [pow_one] using hW₁_pow_int x 1
  have hW₂_K2 : ∀ x, Integrable W₂ (M.KLevel θ l x) := fun x ↦ by
    simpa [pow_one] using hW₂_pow_int x 1
  obtain ⟨hW₁_pi₁, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ' l) hr (hA1.invariant_KLevel θ' l)
  obtain ⟨hW₂_pi₂, hW₂_pi₂_le⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ l) hr (hA1.invariant_KLevel θ l)
  have hW₂_bdd_self : BddAbove (Set.range fun x ↦
      weightedTVDist W₂ (M.KLevel θ l x) (M.KLevel θ l x) / W₂ x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp
  have hW₂_bdd_pair : BddAbove (Set.range fun x ↦
      weightedTVDist W₂ (M.KLevel θ l x) (M.KLevel θ' l x) / W₂ x) := by
    have hW₂_K1 : ∀ x, Integrable W₂ (M.KLevel θ' l x) := fun x ↦
      ((hW₁_K1 x).const_mul α).mono' hW₂_meas.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
          exact hW₂_le_W₁ u)
    have hW₂_K1_le : ∀ x, ∫ y, W₂ y ∂(M.KLevel θ' l x) ≤ (α ^ 2 * C₂_step) * W₂ x := fun x ↦ by
      calc ∫ y, W₂ y ∂(M.KLevel θ' l x)
          ≤ ∫ y, α * W₁ y ∂(M.KLevel θ' l x) :=
            integral_mono (hW₂_K1 x) ((hW₁_K1 x).const_mul α) hW₂_le_W₁
        _ = α * ∫ y, W₁ y ∂(M.KLevel θ' l x) := integral_const_mul _ _
        _ ≤ α * (C₂_step * W₁ x) :=
            mul_le_mul_of_nonneg_left
              (rpow_integral_le_of_drift (hA1.drift_level θ' l) hr x) (zero_le_one.trans hα)
        _ ≤ α * (C₂_step * (α * W₂ x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hW₁_le_W₂ x) (zero_le_one.trans hC₂_step))
              (zero_le_one.trans hα)
        _ = (α ^ 2 * C₂_step) * W₂ x := by ring
    exact bddAbove_kernelWeightedNorm_of_integral_le hW₂_ge1
      (rpow_integral_le_of_drift (hA1.drift_level θ l) hr)
      hW₂_K1_le hW₂_K2 hW₂_K1
  have hK_tv : ∀ y, weightedTVDist W₂ (M.KLevel θ' l y) (M.KLevel θ l y) ≤
      (hA1.C12 r * |θ - θ'| ^ hA1.zeta * α) * W₁ y := by
    intro y
    rw [weightedTVDist_symm]
    have hKy : weightedTVDist W₂ (M.KLevel θ l y) (M.KLevel θ' l y) ≤
        hA1.C12 r * |θ - θ'| ^ hA1.zeta * W₂ y :=
      ((div_le_iff₀ (zero_lt_one.trans_le (hW₂_ge1 y))).mp (le_ciSup hW₂_bdd_pair y)).trans
        (mul_le_mul_of_nonneg_right (hA1.kernel_level_holder r hr θ θ' l)
          (zero_lt_one.trans_le (hW₂_ge1 y)).le)
    calc weightedTVDist W₂ (M.KLevel θ l y) (M.KLevel θ' l y)
        ≤ hA1.C12 r * |θ - θ'| ^ hA1.zeta * W₂ y := hKy
      _ ≤ hA1.C12 r * |θ - θ'| ^ hA1.zeta * (α * W₁ y) :=
          mul_le_mul_of_nonneg_left (hW₂_le_W₁ y)
            (mul_nonneg (hA1.C12_pos r hr).le (Real.rpow_nonneg (abs_nonneg _) _))
      _ = (hA1.C12 r * |θ - θ'| ^ hA1.zeta * α) * W₁ y := by ring
  obtain ⟨hgen1, hgen2⟩ := poissonSol_perturb_general
    (hA1.invariant_KLevel θ' l) (hA1.invariant_KLevel θ l)
    hW₁_meas hW₂_meas hW₁_ge1 hW₂_ge1 hα hW₂_le_W₁ hC₂_step
    (rpow_integral_le_of_drift (hA1.drift_level θ l) hr)
    hW₂_pi₂_le hMr hMr hρ0.le hρ1 hρ0.le hρ1
    hW₁_pow_int hW₂_pow_int hW₂_K2 hW₁_pi₁ hW₂_pi₂ hW₂_bdd_self
    (fun {ψ} hψ {Cψ} hCψ hle z n ↦ hgeom (hA1.doeblin_level θ' l) (hA1.drift_level θ' l)
      (hA1.invariant_KLevel θ' l) hψ hCψ hle z n)
    (fun {ψ} hψ {Cψ} hCψ hle z n ↦ hgeom (hA1.doeblin_level θ l) (hA1.drift_level θ l)
      (hA1.invariant_KLevel θ l) hψ hCψ hle z n)
    hφ_meas hφ_meas hMφ le_rfl
    (mul_nonneg (mul_nonneg (hA1.C12_pos r hr).le (Real.rpow_nonneg (abs_nonneg _) _))
      (zero_le_one.trans hα))
    le_rfl (mul_nonneg (hA1.C12_pos r hr).le (Real.rpow_nonneg (abs_nonneg _) _)) le_rfl
    hφ_le (fun y ↦ by simp) hK_tv
    (by simp [kernelWeightedNorm_def])
    (hA1.pi_level_holder r hr θ θ' l)
    (fun y ↦ by simp [markovOpFun_def])
  have hC12_nn : 0 ≤ hA1.C12 r := (hA1.C12_pos r hr).le
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_sub_comm]
    have hhold_nn : 0 ≤ |θ - θ'| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
    calc |poissonSol (M.KLevel θ' l) (M.piLevel θ' l) φ x -
            poissonSol (M.KLevel θ l) (M.piLevel θ l) φ x|
        ≤ C_base *
            (Mφ * (hA1.C12 r * |θ - θ'| ^ hA1.zeta * α + hA1.C12 r * |θ - θ'| ^ hA1.zeta) +
              0 + (0 * 0 + 0)) * W₁ x := hgen1 x
      _ ≤ C_base *
            (Mφ * (hA1.C12 r * |θ - θ'| ^ hA1.zeta * α + hA1.C12 r * |θ - θ'| ^ hA1.zeta)) *
            (α * W₂ x) := by
          simp only [add_zero, zero_mul]
          exact mul_le_mul_of_nonneg_left (hW₁_le_W₂ x) (by positivity)
      _ = C_theta * Mφ * |θ - θ'| ^ hA1.zeta * W₂ x := by dsimp [C_theta]; ring
  · rw [abs_sub_comm]
    have hhold_nn : 0 ≤ |θ - θ'| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
    calc |markovOpFun (M.KLevel θ' l)
              (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) φ) x -
            markovOpFun (M.KLevel θ l)
              (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x|
        ≤ C_base *
            (Mφ * (hA1.C12 r * |θ - θ'| ^ hA1.zeta * α + hA1.C12 r * |θ - θ'| ^ hA1.zeta) +
              0 * 0 + 0) * W₁ x := hgen2 x
      _ ≤ C_base *
            (Mφ * (hA1.C12 r * |θ - θ'| ^ hA1.zeta * α + hA1.C12 r * |θ - θ'| ^ hA1.zeta)) *
            (α * W₂ x) := by
          simp only [add_zero, zero_mul]
          exact mul_le_mul_of_nonneg_left (hW₁_le_W₂ x) (by positivity)
      _ = C_theta * Mφ * |θ - θ'| ^ hA1.zeta * W₂ x := by dsimp [C_theta]; ring

end LemmaA3

end Papers.arxiv_2504_06603

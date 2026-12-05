module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.Basic
public import Papers.arxiv_2512_04523.AHPE
public import Papers.arxiv_2512_04523.BundleTermination
public import Papers.arxiv_2512_04523.SmoothInexactBridge

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Accelerated Proximal Bundle Method (`A-PBM`) and Connection to Nesterov's AGD

Formalization of the main accelerated proximal bundle method (`alg:A-PBM-main`), its
$\mathcal{O}(1/k^2)$ convergence rate (`eq:PBM-acceleration`) and
$\mathcal{O}(1/\sqrt{\varepsilon})$ total inner-plus-outer iteration complexity
(`eq:PBM-acceleration-complexity`, `thm:A-PBM`) for any $c > 0$, $\rho \ge M / c$, and
$\beta \in [(c + 2\sqrt{c} + 2) / (c + 2\sqrt{c} + 3), 1)$, together with the one-step
termination property and exact reduction to Nesterov's accelerated gradient descent in the
regime $\beta \in (0, 1/2]$, $\rho \ge M$ (`prop:connection-NGD`, `thm:thm-8-lag`, `alg:NGD`),
from Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated proximal bundle method for
convex optimization* (`arXiv:2512.04523v2`).

## Main declarations

* `Papers.«arxiv-2512.04523».prox_subproblem_model_gap_le_decrease`:
  model approximation gap bound $0 \le f(z) - \tilde{f}(z) \le f(y_k) - f(z)$ for quadratically
  close convex lower models (`thm:thm-8-lag`, Liao and Zheng 2025 Theorem 8).
* `Papers.«arxiv-2512.04523».proxDescent_terminates_one_step_of_beta_le_half`,
  `Papers.«arxiv-2512.04523».proxDescent_first_candidate_eq_grad_step`,
  `Papers.«arxiv-2512.04523».proxDescent_numNullSteps_eq_zero_of_beta_le_half`,
  `Papers.«arxiv-2512.04523».proxDescent_inexact_subdiff_of_beta_le_half`,
  `Papers.«arxiv-2512.04523».acceleratedPBM_reduces_to_nesterovAGD`,
  `Papers.«arxiv-2512.04523».exists_acceleratedPBMSeq_of_beta_le_half`,
  `Papers.«arxiv-2512.04523».exists_acceleratedPBM_eq_nesterovAGD_of_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».exists_acceleratedPBMSeq_nondegenerate_of_beta_le_half`,
  `Papers.«arxiv-2512.04523».exists_acceleratedPBM_eq_nesterovAGD_nondegenerate`:
  one-step termination of `ProxDescent` for $\beta \le 1/2$, $\rho \ge M$
  (`prop:connection-NGD`), exact equivalence with Nesterov's AGD (`alg:NGD`), and zero-null-step
  convergence/complexity and witnesses (`IsAcceleratedPBMSeq.exists_simplifiedAHPE_of_beta_le_half`,
  `accelerated_pbm_convergence_of_beta_le_half`, `accelerated_pbm_total_iters_le_of_beta_le_half`).
* `Papers.«arxiv-2512.04523».IsAcceleratedPBMSeq.exists_simplifiedAHPE`,
  `Papers.«arxiv-2512.04523».accelerated_pbm_convergence`,
  `Papers.«arxiv-2512.04523».accelerated_pbm_total_iters_le`,
  `Papers.«arxiv-2512.04523».accelerated_pbm_total_iters_exists`:
  full `arXiv:2512.04523v2` accelerated convergence (`eq:PBM-acceleration`) and total
  inner-plus-outer iteration complexity (`eq:PBM-acceleration-complexity`, `thm:A-PBM`) for
  $\rho \ge M / c$ ($c > 0$) and $\beta \in [(c + 2\sqrt{c} + 2) / (c + 2\sqrt{c} + 3), 1)$.
* `Papers.«arxiv-2512.04523».exists_acceleratedPBMSeq_of_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».exists_acceleratedPBMSeq_nondegenerate`:
  constructive existence of `IsAcceleratedPBMSeq` trajectories for all $\beta \in (0, 1)$,
  $\rho > 0$, and non-vacuity witnesses on nontrivial Hilbert spaces.

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* `\label{thm:thm-8-lag}`: `prox_subproblem_model_gap_le_decrease`.
* `\label{prop:connection-NGD}`: `proxDescent_terminates_one_step_of_beta_le_half`,
  `proxDescent_first_candidate_eq_grad_step`, `proxDescent_numNullSteps_eq_zero_of_beta_le_half`,
  `proxDescent_inexact_subdiff_of_beta_le_half`.
* `\label{alg:NGD}`: `acceleratedPBM_reduces_to_nesterovAGD`,
  `exists_acceleratedPBM_eq_nesterovAGD_of_hasLipschitzGrad`,
  `exists_acceleratedPBM_eq_nesterovAGD_nondegenerate`.
* `\label{alg:A-PBM-main}`, `\label{thm:A-PBM}`, `\label{eq:PBM-acceleration}`,
  `\label{eq:PBM-acceleration-complexity}`: `IsAcceleratedPBMSeq.exists_simplifiedAHPE`,
  `accelerated_pbm_convergence`, `accelerated_pbm_total_iters_le`,
  `accelerated_pbm_total_iters_exists`, `exists_acceleratedPBMSeq_of_hasLipschitzGrad`,
  `exists_acceleratedPBMSeq_nondegenerate`.

## Source notes

Sharpness counterexamples demonstrating that the $\beta$ lower bounds in
`lemma:smooth-epsilon-bound` (`SmoothInexactBridge.lean`) and `thm:A-PBM` cannot be relaxed to
arbitrary $\beta \in (0, 1)$ live in `InexactBridgeSharpness.lean` and
`AcceleratedPBMSharpness.lean`.
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section NesterovAGDConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Model gap vs objective decrease bound (`thm:thm-8-lag`, Liao and Zheng 2025 Theorem 8):
if `0 < α ≤ θ`, `fModel` is convex and satisfies
`fModel x ≤ f x ≤ fModel x + (α / 2) * ‖x - yₖ‖ ^ 2` for all `x`, and `z` minimizes
`x ↦ fModel x + (θ / 2) * ‖x - yₖ‖ ^ 2`, then `0 ≤ f z - fModel z ≤ f yₖ - f z`. -/
theorem prox_subproblem_model_gap_le_decrease {f fModel : E → ℝ} {α θ : ℝ} {yₖ z : E}
    (hα : 0 < α) (hθ : α ≤ θ) (hconv : ConvexOn ℝ univ fModel)
    (happrox : ∀ x : E, fModel x ≤ f x ∧ f x ≤ fModel x + α / 2 * ‖x - yₖ‖ ^ 2)
    (hmin : IsProxSubproblemMinimizer fModel θ yₖ z) :
    0 ≤ f z - fModel z ∧ f z - fModel z ≤ f yₖ - f z := by
  refine ⟨sub_nonneg.2 (happrox z).1, ?_⟩
  have hθ_pos : 0 < θ := hα.trans_le hθ
  have hgrowth := prox_subproblem_quad_growth hconv hθ_pos hmin yₖ
  have hyk_low := (happrox yₖ).1
  have hz_up := (happrox z).2
  have hnorm_symm : ‖yₖ - z‖ ^ 2 = ‖z - yₖ‖ ^ 2 := by rw [norm_sub_rev]
  have hα_le_θ : α / 2 * ‖z - yₖ‖ ^ 2 ≤ θ / 2 * ‖z - yₖ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hzero : ‖yₖ - yₖ‖ ^ 2 = 0 := by simp
  rw [hzero, mul_zero, add_zero, hnorm_symm] at hgrowth
  linarith

/-- One-step termination of `ProxDescent(yₖ, β, ρ)` (`prop:connection-NGD`): when `f` is
`M`-smooth, `β ≤ 1 / 2`, and `0 < ρ` with `M ≤ ρ`, the very first candidate `z 1` satisfies
`SatisfiesDescentTest f (fModel 0) β yₖ (z 1)`. -/
theorem proxDescent_terminates_one_step_of_beta_le_half {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) :
    SatisfiesDescentTest f (fModel 0) β yₖ (z 1) := by
  obtain ⟨v₀, hv₀, hsub₀⟩ := hbm.subgrad_lower 0
  have hv₀_eq : v₀ = g yₖ := by
    have hv' : v₀ ∈ realSubdiff f yₖ := hbm.init_eq ▸ hv₀
    exact eq_grad_of_mem_realSubdiff_of_hasLipschitzGrad hsmooth hv'
  have happrox : ∀ x : E, fModel 0 x ≤ f x ∧ f x ≤ fModel 0 x + ρ / 2 * ‖x - yₖ‖ ^ 2 := by
    intro x
    refine ⟨hbm.lower_approx 0 x, ?_⟩
    have h1 := hsmooth.apply_le_add_inner_add_div_norm_sq yₖ x
    have h2 := hsub₀ x
    rw [hbm.init_eq, hv₀_eq] at h2
    have hM_le : M / 2 * ‖x - yₖ‖ ^ 2 ≤ ρ / 2 * ‖x - yₖ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMρ (by norm_num)) (sq_nonneg _)
    linarith
  obtain ⟨hgap_nonneg, hgap_le⟩ := prox_subproblem_model_gap_le_decrease hρ le_rfl
    (hbm.model_convex 0) happrox (hbm.trial_min 0)
  rw [satisfiesDescentTest_iff]
  have hdec_nonneg : 0 ≤ f yₖ - f (z 1) := le_trans hgap_nonneg hgap_le
  have h1 : β * (f yₖ - fModel 0 (z 1)) ≤ 1 / 2 * (f yₖ - fModel 0 (z 1)) :=
    mul_le_mul_of_nonneg_right hβ (by linarith)
  linarith

/-- When the initial bundle model is the exact linearization `w ↦ f yₖ + ⟪g yₖ, w - yₖ⟫`,
the first candidate `z 1` equals the gradient step `yₖ - ρ⁻¹ • g yₖ` (Section 3.3). -/
theorem proxDescent_first_candidate_eq_grad_step {f : E → ℝ} {g : E → E} {ρ : ℝ} (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel)
    (hf0 : fModel 0 = fun w ↦ f yₖ + ⟪g yₖ, w - yₖ⟫) :
    z 1 = yₖ - ρ⁻¹ • g yₖ := by
  have hmin_grad : IsProxSubproblemMinimizer (fModel 0) ρ yₖ (yₖ - ρ⁻¹ • g yₖ) := by
    rw [isProxSubproblemMinimizer_iff]
    intro y
    rw [hf0]
    set z₀ := yₖ - ρ⁻¹ • g yₖ
    have hdiff : z₀ - yₖ = -(ρ⁻¹ • g yₖ) := sub_sub_cancel_left yₖ (ρ⁻¹ • g yₖ)
    have hsub : y - yₖ = (y - z₀) + (z₀ - yₖ) := by abel
    have hnorm : ‖y - yₖ‖ ^ 2 = ‖y - z₀‖ ^ 2 + 2 * ⟪z₀ - yₖ, y - z₀⟫ + ‖z₀ - yₖ‖ ^ 2 :=
      norm_sub_sq_expand y z₀ yₖ
    have hinner1 : ⟪g yₖ, z₀ - yₖ⟫ = -ρ⁻¹ * ‖g yₖ‖ ^ 2 := by
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hinner2 : ⟪z₀ - yₖ, y - z₀⟫ = -ρ⁻¹ * ⟪g yₖ, y - z₀⟫ := by
      rw [hdiff, inner_neg_left, real_inner_smul_left]
      ring
    have hnorm0 : ‖z₀ - yₖ‖ ^ 2 = (ρ⁻¹) ^ 2 * ‖g yₖ‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), mul_pow]
    have hinner_y : ⟪g yₖ, y - yₖ⟫ = ⟪g yₖ, y - z₀⟫ + ⟪g yₖ, z₀ - yₖ⟫ := by
      rw [hsub, inner_add_right]
    have hnonneg : 0 ≤ ρ / 2 * ‖y - z₀‖ ^ 2 := by positivity
    have hcancel : ρ / 2 * (‖y - z₀‖ ^ 2 + 2 * (-ρ⁻¹ * ⟪g yₖ, y - z₀⟫) +
        (ρ⁻¹) ^ 2 * ‖g yₖ‖ ^ 2) =
        ρ / 2 * ‖y - z₀‖ ^ 2 - ⟪g yₖ, y - z₀⟫ + (2 * ρ)⁻¹ * ‖g yₖ‖ ^ 2 := by
      field_simp [hρ.ne']
      ring
    have hcancel0 : ρ / 2 * ((ρ⁻¹) ^ 2 * ‖g yₖ‖ ^ 2) = (2 * ρ)⁻¹ * ‖g yₖ‖ ^ 2 := by
      field_simp [hρ.ne']
    dsimp only
    rw [hnorm, hinner_y, hinner1, hinner2, hnorm0] at *
    linarith
  exact (hbm.trial_min 0).unique (hbm.model_convex 0) hρ hmin_grad

/-- When `β ≤ 1 / 2` and `0 < ρ` with `M ≤ ρ`, any `IsProxDescentOutput` has `numNullSteps = 0`
(`prop:connection-NGD`). -/
theorem proxDescent_numNullSteps_eq_zero_of_beta_le_half {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ) {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    numNullSteps = 0 := by
  obtain ⟨z, fModel, hbm, hnull, _, _⟩ := hout
  by_contra hne
  have hpos : 0 < numNullSteps := Nat.pos_of_ne_zero hne
  exact hnull 0 hpos (proxDescent_terminates_one_step_of_beta_le_half hsmooth hβ hρ hMρ hbm)

/-- In the one-step regime `β ≤ 1 / 2`, `0 < ρ`, `M ≤ ρ`, any `IsProxDescentOutput` yields an
inexact subgradient satisfying `eq:A-HPE-condition` (`prop:connection-NGD`,
`prop:inexact-subgrad`). -/
theorem proxDescent_inexact_subdiff_of_beta_le_half {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ) {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    ∃ (eps : ℝ) (v : E),
      0 ≤ eps ∧ v ∈ realEpsSubdiff f eps xNext ∧
      xNext = yₖ - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2 := by
  have h0 := proxDescent_numNullSteps_eq_zero_of_beta_le_half hsmooth hβ hρ hMρ hout
  subst h0
  exact proxDescent_single_step_inexact_subdiff hconv hsmooth hρ hMρ hout

/-- Every `IsAcceleratedPBMSeq` trajectory with `β ≤ 1 / 2` and `M ≤ ρ` unconditionally induces
an `IsSimplifiedAHPESeq` trajectory (Section 3.3 & `prop:connection-NGD`). -/
theorem IsAcceleratedPBMSeq.exists_simplifiedAHPE_of_beta_le_half
    {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) :
    ∃ (v : ℕ → E) (eps : ℕ → ℝ), IsSimplifiedAHPESeq f ρ x y z v eps := by
  have hex : ∀ k : ℕ, ∃ (eps : ℝ) (v : E),
      0 ≤ eps ∧ v ∈ realEpsSubdiff f eps (x (k + 1)) ∧
      x (k + 1) = y k - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖x (k + 1) - y k‖ ^ 2 :=
    fun k ↦ proxDescent_inexact_subdiff_of_beta_le_half hconv hsmooth hβ hρ hMρ
      (hapbm.prox_step k)
  choose epsStep vStep _ hv hx heps_bd using hex
  refine ⟨vStep, fun k ↦ match k with | 0 => 0 | k + 1 => epsStep k, ?_⟩
  exact ⟨hapbm.init_eq, hapbm.extrap_y, hx, hv, heps_bd, hapbm.extrap_z⟩

/-- Exact reduction of `alg:A-PBM-main` to Nesterov's AGD (`alg:NGD`, Section 3.3 &
`prop:connection-NGD`): when `0 < M`, `ρ = M`, `β ≤ 1 / 2`, and each outer iteration initializes
`ProxDescent` with the tangent model `w ↦ f (y k) + ⟪g (y k), w - y k⟫`, every oracle call
terminates in `0` null steps (`1` inner step) with `x (k + 1) = y k - M⁻¹ • g (y k)`, yielding
both `IsAcceleratedPBMSeq` and `IsNesterovAGDSeq`. -/
theorem acceleratedPBM_reduces_to_nesterovAGD {f : E → ℝ} {g : E → E} {M β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hM : 0 < M) (hβ1 : β ≤ 1 / 2)
    {x y z : ℕ → E}
    (hz0 : z 0 = x 0)
    (hy : ∀ k : ℕ,
      y k = (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k)
    (hz : ∀ k : ℕ, z (k + 1) = z k - ahpeStepA k • (y k - x (k + 1)))
    (hmodels : ∀ k : ℕ, ∃ (zIn : ℕ → E) (fModel : ℕ → E → ℝ),
      IsBundleModelSeq f M (y k) zIn fModel ∧
      (fModel 0 = fun w ↦ f (y k) + ⟪g (y k), w - y k⟫) ∧
      x (k + 1) = zIn 1) :
    IsAcceleratedPBMSeq f β M x y z (fun _ ↦ 0) ∧
    IsNesterovAGDSeq g M x y z := by
  have hprox : ∀ k : ℕ, IsProxDescentOutput f β M (y k) (x (k + 1)) 0 := by
    intro k
    obtain ⟨zIn, fModel, hbm, _, hxNext⟩ := hmodels k
    refine ⟨zIn, fModel, hbm, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_, hxNext⟩
    exact proxDescent_terminates_one_step_of_beta_le_half hsmooth hβ1 hM le_rfl hbm
  have hx_grad : ∀ k : ℕ, x (k + 1) = y k - M⁻¹ • g (y k) := by
    intro k
    obtain ⟨zIn, fModel, hbm, hf0, hxNext⟩ := hmodels k
    rw [hxNext]
    exact proxDescent_first_candidate_eq_grad_step hM hbm hf0
  exact ⟨⟨hz0, hy, hprox, hz⟩, ⟨hz0, fun k ↦ ⟨hy k, hx_grad k, hz k⟩⟩⟩

/-- Accelerated convergence rate for `alg:A-PBM-main` in the one-step regime `β ≤ 1 / 2`,
`ρ ≥ M` (`prop:connection-NGD`, `thm:monteiro-conv-main`): for convex `M`-smooth `f` with
`(optSet f).Nonempty`, `0 < ρ`, `M ≤ ρ`, and `β ≤ 1 / 2`, every `k ≥ 1` satisfies
`f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / k ^ 2`. -/
theorem accelerated_pbm_convergence_of_beta_le_half {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ1 : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    (hne : (optSet f).Nonempty)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) (k : ℕ) (hk : 1 ≤ k) :
    f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (k : ℝ) ^ 2 := by
  obtain ⟨v, eps, hseq⟩ :=
    hapbm.exists_simplifiedAHPE_of_beta_le_half hconv hsmooth hβ1 hρ hMρ
  exact simplified_ahpe_convergence hρ hne hseq hk

private lemma total_iters_horizon_aux {f : E → ℝ} {g : E → E} {M ρ β ε : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hε : 0 < ε)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps)
    (hrate : ∀ K : ℕ, 1 ≤ K →
      f (x K) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (K : ℝ) ^ 2) :
    (∀ T : ℕ, (T : ℝ) ≤ Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) →
      ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
          Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)) ∧
    (∀ K : ℕ, 1 ≤ K →
      Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) ≤ (K : ℝ) →
      f (x K) - optVal f ≤ ε) := by
  refine ⟨fun T hT ↦ ?_, fun K hK1 hK ↦ ?_⟩
  · have hsum : ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (T : ℝ) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) :=
      sum_add_one_le_mul_of_forall_le fun k _ ↦
        proxDescentOutput_inner_iters_le hconv hsmooth hβ0 hβ1 hρ (hapbm.prox_step k)
    have hM : 0 ≤ M := hsmooth.nonneg
    have h1β : 0 < 1 - β := sub_pos.2 hβ1
    have hconst_nonneg : 0 ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by positivity
    calc ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ)
        ≤ (T : ℝ) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) := hsum
      _ ≤ Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) *
            (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) :=
          mul_le_mul_of_nonneg_right hT hconst_nonneg
      _ = (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
            Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) := by ring
  · have hk := hrate K hK1
    have hrad_nonneg : 0 ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε := by positivity
    have hsq : 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε ≤ (K : ℝ) ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK 2
      rwa [Real.sq_sqrt hrad_nonneg] at hpow
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
    have hKsq_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hK_pos
    have hmul : 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 ≤ ε * (K : ℝ) ^ 2 := by
      have hmul' := (div_le_iff₀ hε).1 hsq
      linarith [show (K : ℝ) ^ 2 * ε = ε * (K : ℝ) ^ 2 by ring]
    have hdiv : 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (K : ℝ) ^ 2 ≤ ε :=
      (div_le_iff₀ hKsq_pos).2 hmul
    linarith

/-- Total inner-plus-outer iteration complexity bound for `alg:A-PBM-main` in the one-step regime
`β ∈ (0, 1 / 2]`, `ρ ≥ M` (`prop:connection-NGD`, `lemma:descent-step`). -/
theorem accelerated_pbm_total_iters_le_of_beta_le_half {f : E → ℝ} {g : E → E} {M ρ β ε : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    (hne : (optSet f).Nonempty) (hε : 0 < ε)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) :
    (∀ T : ℕ, (T : ℝ) ≤ Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) →
      ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
          Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)) ∧
    (∀ K : ℕ, 1 ≤ K →
      Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) ≤ (K : ℝ) →
      f (x K) - optVal f ≤ ε) :=
  total_iters_horizon_aux hconv hsmooth hβ0 (by linarith) hρ hε hapbm fun K hK1 ↦
    accelerated_pbm_convergence_of_beta_le_half hconv hsmooth hβ1 hρ hMρ hne hapbm K hK1

private def apbmConstructXZ (g : E → E) (ρ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let (xk, zk) := apbmConstructXZ g ρ x₀ k
    let yk := (ahpeCumA k / ahpeCumA (k + 1)) • xk + (ahpeStepA k / ahpeCumA (k + 1)) • zk
    let xNext := yk - ρ⁻¹ • g yk
    (xNext, zk - ahpeStepA k • (yk - xNext))

/-- Constructive existence of an `IsAcceleratedPBMSeq` trajectory with zero null steps for any
convex `M`-smooth objective `f`, gradient `g`, `β ≤ 1 / 2`, `0 < ρ` with `M ≤ ρ`, and
initial point `x₀ : E`. -/
theorem exists_acceleratedPBMSeq_of_beta_le_half {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ1 : β ≤ 1 / 2) (hρ : 0 < ρ) (hMρ : M ≤ ρ) (x₀ : E) :
    ∃ (x y z : ℕ → E),
      x 0 = x₀ ∧ IsAcceleratedPBMSeq f β ρ x y z (fun _ ↦ 0) := by
  let x : ℕ → E := fun k ↦ (apbmConstructXZ g ρ x₀ k).1
  let z : ℕ → E := fun k ↦ (apbmConstructXZ g ρ x₀ k).2
  let y : ℕ → E := fun k ↦
    (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k
  refine ⟨x, y, z, rfl, ⟨rfl, fun _ ↦ rfl, fun k ↦ ?_, fun _ ↦ rfl⟩⟩
  obtain ⟨zIn, fModel, hbm, hf0⟩ := exists_bundleModelSeq_of_hasLipschitzGrad hconv hsmooth hρ (y k)
  have hz1 : x (k + 1) = zIn 1 :=
    (proxDescent_first_candidate_eq_grad_step hρ hbm hf0).symm
  refine ⟨zIn, fModel, hbm, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_, hz1⟩
  exact proxDescent_terminates_one_step_of_beta_le_half hsmooth hβ1 hρ hMρ hbm

/-- Constructive simultaneous realization of `IsAcceleratedPBMSeq` and `IsNesterovAGDSeq` when
`0 < M`, `ρ = M`, and `β ≤ 1 / 2` (`alg:NGD`, `prop:connection-NGD`). -/
theorem exists_acceleratedPBM_eq_nesterovAGD_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hM : 0 < M) (hβ1 : β ≤ 1 / 2) (x₀ : E) :
    ∃ (x y z : ℕ → E),
      x 0 = x₀ ∧
      IsAcceleratedPBMSeq f β M x y z (fun _ ↦ 0) ∧
      IsNesterovAGDSeq g M x y z := by
  let x : ℕ → E := fun k ↦ (apbmConstructXZ g M x₀ k).1
  let z : ℕ → E := fun k ↦ (apbmConstructXZ g M x₀ k).2
  let y : ℕ → E := fun k ↦
    (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k
  refine ⟨x, y, z, rfl, acceleratedPBM_reduces_to_nesterovAGD hsmooth hM hβ1
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) fun k ↦ ?_⟩
  obtain ⟨zIn, fModel, hbm, hf0⟩ := exists_bundleModelSeq_of_hasLipschitzGrad hconv hsmooth hM (y k)
  exact ⟨zIn, fModel, hbm, hf0, (proxDescent_first_candidate_eq_grad_step hM hbm hf0).symm⟩

omit [InnerProductSpace ℝ E] in
private lemma half_mul_norm_sq_opt_props {M : ℝ} (hM : 0 < M) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    (optSet f).Nonempty ∧ x₀ ∉ optSet f := by
  intro f
  refine ⟨⟨0, mem_optSet_iff.mpr fun y ↦ ?_⟩, fun hmem ↦ ?_⟩
  · simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have hle := mem_optSet_iff.mp hmem 0
    dsimp only [f] at hle
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    have hpos : 0 < (M / 2) * ‖x₀‖ ^ 2 :=
      mul_pos (half_pos hM) (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
    linarith

/-- Standing-hypothesis non-vacuity witness for `IsAcceleratedPBMSeq` in the one-step regime
`0 < β ≤ 1 / 2`, `M ≤ ρ` on any nontrivial Hilbert space `E`: on `f x = (M / 2) * ‖x‖ ^ 2` with
`0 < M`, all standing hypotheses hold jointly and there exists an `IsAcceleratedPBMSeq`
trajectory starting at a non-optimal point `x 0 ≠ 0`. -/
theorem exists_acceleratedPBMSeq_nondegenerate_of_beta_le_half [Nontrivial E] {M ρ β : ℝ}
    (hM : 0 < M) (hMρ : M ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) ∧
    0 < ρ ∧
    0 < β ∧
    β ≤ 1 / 2 ∧
    (optSet f).Nonempty ∧
    ∃ (x y z : ℕ → E),
      x 0 ≠ 0 ∧
      x 0 ∉ optSet f ∧
      IsAcceleratedPBMSeq f β ρ x y z (fun _ ↦ 0) := by
  intro f
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hconv : ConvexOn ℝ univ f := convexOn_half_mul_norm_sq hM.le
  have hsmooth : TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) :=
    hasLipschitzGrad_half_mul_norm_sq hM.le
  have hρ : 0 < ρ := hM.trans_le hMρ
  obtain ⟨x, y, z, hx0, hapbm⟩ :=
    exists_acceleratedPBMSeq_of_beta_le_half hconv hsmooth hβ1 hρ hMρ x₀
  obtain ⟨hopt, hnot⟩ := half_mul_norm_sq_opt_props hM hx₀
  exact ⟨hconv, hsmooth, hρ, hβ0, hβ1, hopt, x, y, z, hx0 ▸ hx₀, hx0 ▸ hnot, hapbm⟩

/-- Standing-hypothesis non-vacuity witness for the simultaneous realization of
`IsAcceleratedPBMSeq` and `IsNesterovAGDSeq` (`alg:NGD`, `prop:connection-NGD`) on any nontrivial
Hilbert space `E`: for any `0 < M` and `0 < β ≤ 1 / 2`, on `f x = (M / 2) * ‖x‖ ^ 2` with
gradient `g x = M • x`, all standing hypotheses hold jointly and there exist trajectories starting
at a non-optimal point `x 0 ≠ 0`. -/
theorem exists_acceleratedPBM_eq_nesterovAGD_nondegenerate [Nontrivial E] {M β : ℝ}
    (hM : 0 < M) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) ∧
    0 < M ∧
    0 < β ∧
    β ≤ 1 / 2 ∧
    (optSet f).Nonempty ∧
    ∃ (x y z : ℕ → E),
      x 0 ≠ 0 ∧
      x 0 ∉ optSet f ∧
      IsAcceleratedPBMSeq f β M x y z (fun _ ↦ 0) ∧
      IsNesterovAGDSeq (fun x : E ↦ M • x) M x y z := by
  intro f
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hconv : ConvexOn ℝ univ f := convexOn_half_mul_norm_sq hM.le
  have hsmooth : TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) :=
    hasLipschitzGrad_half_mul_norm_sq hM.le
  obtain ⟨x, y, z, hx0, hapbm, hagd⟩ :=
    exists_acceleratedPBM_eq_nesterovAGD_of_hasLipschitzGrad hconv hsmooth hM hβ1 x₀
  obtain ⟨hopt, hnot⟩ := half_mul_norm_sq_opt_props hM hx₀
  exact ⟨hconv, hsmooth, hM, hβ0, hβ1, hopt, x, y, z, hx0 ▸ hx₀, hx0 ▸ hnot, hapbm, hagd⟩

end NesterovAGDConnection

section AcceleratedPBM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every `IsAcceleratedPBMSeq` trajectory on an `M`-smooth objective with `0 < c`, `0 < ρ`,
`M / c ≤ ρ`, and `(c + 2 * √c + 2) / (c + 2 * √c + 3) ≤ β < 1` induces an
`IsSimplifiedAHPESeq` trajectory via `lemma:smooth-epsilon-bound` (Section 4.2). -/
theorem IsAcceleratedPBMSeq.exists_simplifiedAHPE
    {f : E → ℝ} {g : E → E} {M c ρ β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hc : 0 < c) (hρ : 0 < ρ) (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) :
    ∃ (v : ℕ → E) (eps : ℕ → ℝ), IsSimplifiedAHPESeq f ρ x y z v eps := by
  have hex : ∀ k : ℕ, ∃ (eps : ℝ) (v : E),
      0 ≤ eps ∧ v ∈ realEpsSubdiff f eps (x (k + 1)) ∧
      x (k + 1) = y k - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖x (k + 1) - y k‖ ^ 2 :=
    fun k ↦ proxDescent_inexact_subdiff_of_smooth hsmooth hc hρ hMρ hβ_lo hβ_hi
      (hapbm.prox_step k)
  choose epsStep vStep _ hv hx heps_bd using hex
  refine ⟨vStep, fun k ↦ match k with | 0 => 0 | k + 1 => epsStep k, ?_⟩
  exact ⟨hapbm.init_eq, hapbm.extrap_y, hx, hv, heps_bd, hapbm.extrap_z⟩

/-- Accelerated convergence theorem for `alg:A-PBM-main` (`thm:A-PBM`, `eq:PBM-acceleration`):
if `f` is `M`-smooth, `0 < c`, `0 < ρ` with `M / c ≤ ρ`,
`(c + 2 * √c + 2) / (c + 2 * √c + 3) ≤ β < 1`, `(optSet f).Nonempty`, and
`(x, y, z, numNullSteps)` is an `IsAcceleratedPBMSeq` trajectory, then for every `k ≥ 1`,
`f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / k ^ 2`. -/
theorem accelerated_pbm_convergence {f : E → ℝ} {g : E → E} {M c ρ β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hc : 0 < c) (hρ : 0 < ρ) (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1)
    (hne : (optSet f).Nonempty)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) (k : ℕ) (hk : 1 ≤ k) :
    f (x k) - optVal f ≤ 2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (k : ℝ) ^ 2 := by
  obtain ⟨v, eps, hseq⟩ := hapbm.exists_simplifiedAHPE hsmooth hc hρ hMρ hβ_lo hβ_hi
  exact simplified_ahpe_convergence hρ hne hseq hk

/-- Total inner-plus-outer iteration complexity bound for `alg:A-PBM-main` (`thm:A-PBM`,
`eq:PBM-acceleration-complexity`, horizon form): for convex `M`-smooth `f` with
`(optSet f).Nonempty`, `0 < c`, `0 < ρ` with `M / c ≤ ρ`,
`(c + 2 * √c + 2) / (c + 2 * √c + 3) ≤ β < 1`, and `0 < ε`, any outer horizon `T` below
`√(2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)` incurs at most
`(16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) * √(2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)`
total inner-plus-outer steps, while every outer iterate `K ≥ 1` above that threshold satisfies
`f (x K) - optVal f ≤ ε`. -/
theorem accelerated_pbm_total_iters_le {f : E → ℝ} {g : E → E} {M c ρ β ε : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hc : 0 < c) (hρ : 0 < ρ) (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1)
    (hne : (optSet f).Nonempty) (hε : 0 < ε)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) :
    (∀ T : ℕ, (T : ℝ) ≤ Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) →
      ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
          Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)) ∧
    (∀ K : ℕ, 1 ≤ K →
      Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) ≤ (K : ℝ) →
      f (x K) - optVal f ≤ ε) := by
  have hd_pos : 0 < c + 2 * Real.sqrt c + 2 := by positivity
  have hβ0 : 0 < β := lt_of_lt_of_le (div_pos hd_pos (by linarith)) hβ_lo
  exact total_iters_horizon_aux hconv hsmooth hβ0 hβ_hi hρ hε hapbm fun K hK1 ↦
    accelerated_pbm_convergence hsmooth hc hρ hMρ hβ_lo hβ_hi hne hapbm K hK1

/-- Constructive ceiling form of the total inner-plus-outer iteration complexity bound for
`alg:A-PBM-main` (`thm:A-PBM`, `eq:PBM-acceleration-complexity`): there exists an outer iterate `K`
bounded by `√(2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) + 1` achieving
`f (x K) - optVal f ≤ ε` with cumulative inner-plus-outer work bounded by
`(16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) * √(2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)`.
-/
theorem accelerated_pbm_total_iters_exists {f : E → ℝ} {g : E → E} {M c ρ β ε : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hc : 0 < c) (hρ : 0 < ρ) (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1)
    (hne : (optSet f).Nonempty) (hε : 0 < ε)
    {x y z : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hapbm : IsAcceleratedPBMSeq f β ρ x y z numNullSteps) :
    ∃ K : ℕ,
      (K : ℝ) ≤ Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) + 1 ∧
      f (x K) - optVal f ≤ ε ∧
      ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
          Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have h1β : 0 < 1 - β := sub_pos.2 hβ_hi
  have hd_pos : 0 < c + 2 * Real.sqrt c + 2 := by positivity
  have hβ0 : 0 < β := lt_of_lt_of_le (div_pos hd_pos (by linarith)) hβ_lo
  set R : ℝ := Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hconst_nn : 0 ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by positivity
  by_cases h0 : f (x 0) - optVal f ≤ ε
  · refine ⟨0, by simp only [Nat.cast_zero]; linarith, h0, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact mul_nonneg hconst_nn hR_nn
  · have hε_lt : ε < f (x 0) - optVal f := lt_of_not_ge h0
    have ⟨x₀Star, hx₀Star⟩ := hne
    have hM_pos : 0 < M := by
      refine lt_of_le_of_ne hM (fun hM0 ↦ ?_)
      have hsub := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hx₀Star (x 0)
      rw [eq_optVal_of_mem_optSet hx₀Star, ← hM0, zero_div, zero_mul] at hsub
      linarith
    have hpt : ∀ xStar ∈ optSet f,
        f (x 0) - optVal f ≤ (M / 2) * dist (x 0) xStar ^ 2 := by
      intro xStar hxStar
      have hsub := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hxStar (x 0)
      rwa [eq_optVal_of_mem_optSet hxStar, ← dist_eq_norm] at hsub
    have hle_inf : f (x 0) - optVal f ≤ (M / 2) * Metric.infDist (x 0) (optSet f) ^ 2 :=
      le_mul_infDist_sq_of_forall_mem hne (x 0) (half_pos hM_pos) (by linarith) hpt
    have hε_inf : ε < (M / 2) * Metric.infDist (x 0) (optSet f) ^ 2 := hε_lt.trans_le hle_inf
    have hsq_le : (2 * Real.sqrt (ρ / M)) ^ 2 ≤
        2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε := by
      have h4_eq : (2 * Real.sqrt (ρ / M)) ^ 2 = (4 * ρ) / M := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hρ.le hM_pos.le)]
        ring
      rw [h4_eq, div_le_div_iff₀ hM_pos hε]
      have hmul : 4 * ρ * ε < 4 * ρ * ((M / 2) * Metric.infDist (x 0) (optSet f) ^ 2) :=
        mul_lt_mul_of_pos_left hε_inf (by positivity)
      linarith
    have hsqrt_le_R : 2 * Real.sqrt (ρ / M) ≤ R := Real.le_sqrt_of_sq_le hsq_le
    set K : ℕ := max 1 ⌈R⌉₊
    have hK1 : 1 ≤ K := le_max_left 1 _
    have hK_le : (K : ℝ) ≤ R + 1 := by
      rcases le_or_gt ⌈R⌉₊ 1 with hle | hgt
      · have hK_eq : K = 1 := max_eq_left hle
        rw [hK_eq]
        norm_num
        exact hR_nn
      · have hK_eq : K = ⌈R⌉₊ := max_eq_right hgt.le
        rw [hK_eq]
        exact (Nat.ceil_lt_add_one hR_nn).le
    have hhorizon := accelerated_pbm_total_iters_le hconv hsmooth hc hρ hMρ hβ_lo hβ_hi hne hε hapbm
    have hR_le_K : R ≤ (K : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 1 ⌈R⌉₊)
    set X : ℝ := (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2)
    have hX_nn : 0 ≤ X := by positivity
    have hsum_sharp : ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤ (K : ℝ) * (6 * X) := by
      have hX_ge : 1 ≤ X := by
        rw [one_le_div (by positivity)]
        have hsq : ρ ^ 2 ≤ (M + ρ) ^ 2 := pow_le_pow_left₀ hρ.le (by linarith) 2
        have h1β_le : 1 - β ≤ 1 := by linarith
        nlinarith [sq_pos_of_pos hρ]
      refine sum_add_one_le_mul_of_forall_le fun k _ ↦ ?_
      have hs := proxDescentOutput_inner_iters_le_sharp hconv hsmooth hβ0 hβ_hi hρ
        (hapbm.prox_step k)
      have h4X : 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) = 4 * X := by
        dsimp only [X]
        ring
      linarith
    refine ⟨K, hK_le, hhorizon.2 K hK1 hR_le_K, ?_⟩
    by_cases hR1 : 1 ≤ R
    · have hK_le_2R : (K : ℝ) ≤ 2 * R := by linarith
      have hsum_12 : ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤ 12 * X * R := by
        calc ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ)
            ≤ (K : ℝ) * (6 * X) := hsum_sharp
          _ ≤ (2 * R) * (6 * X) := mul_le_mul_of_nonneg_right hK_le_2R (by positivity)
          _ = 12 * X * R := by ring
      have hratio1 : 1 ≤ (M + ρ) / ρ := (one_le_div hρ).2 (by linarith)
      have hratio2 : 1 ≤ 1 / (1 - β) := (one_le_div h1β).2 (by linarith)
      have hC_ge : 12 * X ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
        have hmul : 1 ≤ (M + ρ) / ρ * (1 / (1 - β)) := by nlinarith
        have hmulX : 12 * X ≤ 16 * X * ((M + ρ) / ρ * (1 / (1 - β))) := by nlinarith
        have hC_eq : 16 * X * ((M + ρ) / ρ * (1 / (1 - β))) =
            16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
          dsimp only [X]
          field_simp [hρ.ne', h1β.ne']
        linarith
      exact hsum_12.trans (mul_le_mul_of_nonneg_right hC_ge hR_nn)
    · have hR_lt : R < 1 := lt_of_not_ge hR1
      have hceil_le : ⌈R⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hR_lt.le)
      have hK_eq : K = 1 := max_eq_left hceil_le
      have hsum_6 : ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤ 6 * X := by
        simpa [hK_eq] using hsum_sharp
      have hMρ_prod_pos : 0 < Real.sqrt (M * ρ) := Real.sqrt_pos.mpr (mul_pos hM_pos hρ)
      have hsqrt_rel : Real.sqrt (ρ / M) * Real.sqrt (M * ρ) = ρ := by
        rw [← Real.sqrt_mul (div_nonneg hρ.le hM_pos.le)]
        have hsq : (ρ / M) * (M * ρ) = ρ ^ 2 := by field_simp [hM_pos.ne']
        rw [hsq, Real.sqrt_sq hρ.le]
      have hamgm : 2 * Real.sqrt (M * ρ) ≤ M + ρ := by
        have hsq_nn : 0 ≤ (Real.sqrt M - Real.sqrt ρ) ^ 2 := sq_nonneg _
        have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
        have hsqρ : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
        have hmul_sqrt : Real.sqrt M * Real.sqrt ρ = Real.sqrt (M * ρ) :=
          (Real.sqrt_mul hM_pos.le ρ).symm
        nlinarith
      have hC_ge_64 : 64 * X ≤
          16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) * (2 * Real.sqrt (ρ / M)) := by
        have h1β_le : 1 ≤ 1 / (1 - β) := (one_le_div h1β).2 (by linarith)
        have h2_le : 2 ≤ (M + ρ) / Real.sqrt (M * ρ) := (le_div_iff₀ hMρ_prod_pos).2 hamgm
        have hprod : 2 ≤ (1 / (1 - β)) * ((M + ρ) / Real.sqrt (M * ρ)) := by nlinarith
        have h64 : 64 * X ≤ 32 * X * ((1 / (1 - β)) * ((M + ρ) / Real.sqrt (M * ρ))) := by
          nlinarith
        have heq : 32 * X * ((1 / (1 - β)) * ((M + ρ) / Real.sqrt (M * ρ))) =
            16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) * (2 * Real.sqrt (ρ / M)) := by
          have hsqrt_div : Real.sqrt (ρ / M) = ρ / Real.sqrt (M * ρ) :=
            eq_div_of_mul_eq hMρ_prod_pos.ne' hsqrt_rel
          rw [hsqrt_div]
          dsimp only [X]
          field_simp [h1β.ne', hρ.ne', hMρ_prod_pos.ne']
          ring
        linarith
      have h6_le_64 : 6 * X ≤ 64 * X := by nlinarith
      exact hsum_6.trans (h6_le_64.trans (hC_ge_64.trans
        (mul_le_mul_of_nonneg_left hsqrt_le_R hconst_nn)))

/-- Constructive existence of an `IsAcceleratedPBMSeq` trajectory for any convex `M`-smooth
objective `f` with gradient `g`, arbitrary `0 < β < 1`, `0 < ρ`, and initial point `x₀ : E`. -/
theorem exists_acceleratedPBMSeq_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (x₀ : E) :
    ∃ (x y z : ℕ → E) (numNullSteps : ℕ → ℕ),
      x 0 = x₀ ∧ IsAcceleratedPBMSeq f β ρ x y z numNullSteps := by
  classical
  let step : E → E × ℕ := fun yₖ ↦
    let hex := exists_proxDescentOutput_of_hasLipschitzGrad hconv hsmooth hβ0 hβ1 hρ yₖ
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  let xz : ℕ → E × E := Nat.rec (x₀, x₀) fun k p ↦
    let yₖ := (ahpeCumA k / ahpeCumA (k + 1)) • p.1 + (ahpeStepA k / ahpeCumA (k + 1)) • p.2
    let xNext := (step yₖ).1
    (xNext, p.2 - ahpeStepA k • (yₖ - xNext))
  let x : ℕ → E := fun k ↦ (xz k).1
  let z : ℕ → E := fun k ↦ (xz k).2
  let y : ℕ → E := fun k ↦
    (ahpeCumA k / ahpeCumA (k + 1)) • x k + (ahpeStepA k / ahpeCumA (k + 1)) • z k
  let numNullSteps : ℕ → ℕ := fun k ↦ (step (y k)).2
  refine ⟨x, y, z, numNullSteps, rfl, ⟨rfl, fun _ ↦ rfl, fun k ↦ ?_, fun _ ↦ rfl⟩⟩
  exact Classical.choose_spec (Classical.choose_spec
    (exists_proxDescentOutput_of_hasLipschitzGrad hconv hsmooth hβ0 hβ1 hρ (y k)))

/-- Standing-hypothesis non-vacuity witness for `IsAcceleratedPBMSeq` in the full `thm:A-PBM`
regime on any nontrivial Hilbert space `E`: for any `0 < M`, `0 < c`, `M / c ≤ ρ`, and
`(c + 2 * √c + 2) / (c + 2 * √c + 3) ≤ β < 1`, on `f x = (M / 2) * ‖x‖ ^ 2` all standing
hypotheses hold jointly and there exists an `IsAcceleratedPBMSeq` trajectory starting at a
non-optimal point `x 0 ≠ 0`. -/
theorem exists_acceleratedPBMSeq_nondegenerate [Nontrivial E] {M c ρ β : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) ∧
    0 < ρ ∧
    0 < β ∧
    β < 1 ∧
    (optSet f).Nonempty ∧
    ∃ (x y z : ℕ → E) (numNullSteps : ℕ → ℕ),
      x 0 ≠ 0 ∧
      x 0 ∉ optSet f ∧
      IsAcceleratedPBMSeq f β ρ x y z numNullSteps := by
  intro f
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hconv : ConvexOn ℝ univ f := convexOn_half_mul_norm_sq hM.le
  have hsmooth : TauCeti.HasLipschitzGrad M f (fun x : E ↦ M • x) :=
    hasLipschitzGrad_half_mul_norm_sq hM.le
  have hρ : 0 < ρ := (div_pos hM hc).trans_le hMρ
  have hd_pos : 0 < c + 2 * Real.sqrt c + 2 := by positivity
  have hβ0 : 0 < β := lt_of_lt_of_le (div_pos hd_pos (by linarith)) hβ_lo
  obtain ⟨x, y, z, numNullSteps, hx0, hapbm⟩ :=
    exists_acceleratedPBMSeq_of_hasLipschitzGrad hconv hsmooth hβ0 hβ_hi hρ x₀
  obtain ⟨hopt, hnot⟩ := half_mul_norm_sq_opt_props hM hx₀
  exact ⟨hconv, hsmooth, hρ, hβ0, hβ_hi, hopt, x, y, z, numNullSteps,
    hx0 ▸ hx₀, hx0 ▸ hnot, hapbm⟩

end AcceleratedPBM

end Papers.arxiv_2512_04523

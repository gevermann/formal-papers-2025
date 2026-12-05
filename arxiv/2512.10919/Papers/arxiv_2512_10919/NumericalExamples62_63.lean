module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.EqualControls
public import Papers.arxiv_2512_10919.GlobalStability
public import Papers.arxiv_2512_10919.InvariantSet
public import Papers.arxiv_2512_10919.Linearization
public import Papers.arxiv_2512_10919.LocalStability
public import Papers.arxiv_2512_10919.Lyapunov
public import Papers.arxiv_2512_10919.NoisyGlobalStability
public import Papers.arxiv_2512_10919.NoisyGlobalWitnesses
public import Papers.arxiv_2512_10919.StochasticEqualControls
public import Papers.arxiv_2512_10919.StochasticLocal
public import Papers.arxiv_2512_10919.StochasticPreliminaries
public import Papers.arxiv_2512_10919.VariableControlStability
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Numerical Examples 6.2–6.3 and Boundary Counterexample for `thm_globstabst0`

Formalizes Examples `\label{equal_controls}` (Example 6.2) and `\label{ex:more_unstable}`
(Example 6.3) of Section 6, plus the boundary non-positivity counterexample
`(p, 0) ∈ D_{\tilde\alpha,\tilde\beta}` for Theorem `\label{thm:globstabst0}`, in Braverman and
Rodkina, *Global stabilization of the planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.example62_equal_controls`: stochastic equal-control stabilization on
  `example61Params` at $\alpha = \beta = 1/4$ for all $\ell \in (0.189, 1/4)$ (including $\ell =
  0.2$ and $\ell = 0.225$), via `\label{expect_old}`
  (`thm_locKolm_equalControls_of_neg_one_lt_lambdaMax`), together with exact eigenvalue-product
  intervals and threshold characterization.
* `Papers.arxiv_2512_10919.example62_opNorm_criteria_fail`: proof that at $(\alpha, \ell) =
  (1/4, 0.225)$, direct operator-norm criteria (`conjCLM eigenvectorEquiv.symm`, `l2OpNorm`, and
  `linftyOpNorm`) fail (`∫ log ‖·‖ > 0`), showing `thm_locKolm_equalControls` is essential here.
* `Papers.arxiv_2512_10919.RickerParams.example63Params`,
  `Papers.arxiv_2512_10919.example63_thresholds_and_instability`: equilibrium $(5/4, 7/2)$
  (noting the Figure 5, caption misprint $(7/3, 4/3)$), global thresholds
  $> 0.5$, and deterministic instability at both $(0.3, 0.45)$ (text) and $(0.35, 0.45)$
  (Figure 5 caption).
* `Papers.arxiv_2512_10919.thm_globstabst0_boundary_counterexample`: exhibits
  $u_0 = (p, 0) \in D_{\tilde\alpha, \tilde\beta}$ satisfying all standing global stochastic
  hypotheses of Theorem `\label{thm:globstabst0}` except $0 < u_{0, 1}$ whose trajectory remains
  on $\{y = 0\}$ forever and fails to converge to $K$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_10919

section Example62EqualControls

private lemma sqrt_37_bounds : (6.0827 : ℝ) < √37 ∧ √37 < 6.0828 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.0827)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.0828)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma diag_conjCLM_eigenvectorEquiv_symm_opNorm (P : RickerParams) (κ : ℝ) :
    ‖RickerParams.conjCLM P.eigenvectorEquiv.symm (P.pbcJacobian κ κ)‖ =
      max |κ + (1 - κ) * P.lambdaMin| |κ + (1 - κ) * P.lambdaMax| := by
  let T := RickerParams.conjCLM P.eigenvectorEquiv.symm (P.pbcJacobian κ κ)
  let a := |κ + (1 - κ) * P.lambdaMin|
  let b := |κ + (1 - κ) * P.lambdaMax|
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg _)) fun w ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left (abs_nonneg _))
      (norm_nonneg w))).mpr fun i ↦ ?_
    rw [P.conjCLM_eigenvectorEquiv_symm_pbcJacobian]
    have hwi : |w i| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |(κ + (1 - κ) * P.lambdaMin) * w 0| ≤ _
      rw [abs_mul]
      exact mul_le_mul (le_max_left a b) hwi (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
    · change |(κ + (1 - κ) * P.lambdaMax) * w 1| ≤ _
      rw [abs_mul]
      exact mul_le_mul (le_max_right a b) hwi (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
  · refine max_le ?_ ?_
    · have h0 := T.le_opNorm ![1, 0]
      have hnorm : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          fin_cases j <;> simp) ?_
        have hle := norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
        simpa using hle
      rw [hnorm, mul_one] at h0
      have hcoord : |T ![1, 0] 0| ≤ ‖T ![1, 0]‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (T ![1, 0]) 0
      have hval : T ![1, 0] 0 = κ + (1 - κ) * P.lambdaMin := by
        rw [P.conjCLM_eigenvectorEquiv_symm_pbcJacobian]; simp
      rw [hval] at hcoord
      exact hcoord.trans h0
    · have h1 := T.le_opNorm ![0, 1]
      have hnorm : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          fin_cases j <;> simp) ?_
        have hle := norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1
        simpa using hle
      rw [hnorm, mul_one] at h1
      have hcoord : |T ![0, 1] 1| ≤ ‖T ![0, 1]‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (T ![0, 1]) 1
      have hval : T ![0, 1] 1 = κ + (1 - κ) * P.lambdaMax := by
        rw [P.conjCLM_eigenvectorEquiv_symm_pbcJacobian]; simp
      rw [hval] at hcoord
      exact hcoord.trans h1

/-- Equal-control stochastic stabilization for $r = 3, s = 5/2, a = b = 1/2$ and
$\alpha = \beta = 1/4 < \mathcal{A} \approx 0.2975$:
1. The constant-squared coefficient $c^2 = (1/4 + (3/4)\lambda_{\min})^2 \in (1.2889, 1.2891)$
   and noise multiplier $(1 - \lambda_{\min})^2 \in (8.1060, 8.1063)$, giving exact Rademacher
   interval endpoints $\ell_{\mathrm{lo}} \in (0.1887, 0.1890)$ and
   $\ell_{\mathrm{hi}} \in (0.5313, 0.5315)$ for $|c^2 - \ell^2 (1 - \lambda_{\min})^2| < 1$.
2. For every $\ell \in (0.189, 1/4)$ (covering both $\ell = 0.2$ and $\ell = 0.225$),
   `StochControlAdmissible (1/4) (1/4) l l` holds, `expect_old_eq` evaluates to
   $\frac{1}{2}\ln|c^2 - \ell^2(1 - \lambda_{\min})^2| < 0$ under clamped scalar Rademacher
   noise, and `thm_locKolm_equalControls_of_neg_one_lt_lambdaMax` yields local exponential
   stabilization with arbitrary probability $1 - \gamma$.
3. At $\ell = 0.225 = 9/40$, the eigenvalue product satisfies
   $|\mu_1(+1)\mu_1(-1)| \in (0.878, 0.879) < 1$. -/
theorem example62_equal_controls :
    let P := RickerParams.example61Params
    let cSq := (1 / 4 + (1 - 1 / 4) * P.lambdaMin) ^ 2
    let dSq := (1 - P.lambdaMin) ^ 2
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν_rad)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n))
    cSq ∈ Set.Ioo (1.2889 : ℝ) 1.2891 ∧
      dSq ∈ Set.Ioo (8.1060 : ℝ) 8.1063 ∧
      √((cSq - 1) / dSq) ∈ Set.Ioo (0.1887 : ℝ) 0.1890 ∧
      √((cSq + 1) / dSq) ∈ Set.Ioo (0.5313 : ℝ) 0.5315 ∧
      (∀ l ≥ 0, (|cSq - l ^ 2 * dSq| < 1 ↔
        l ∈ Set.Ioo (√((cSq - 1) / dSq)) (√((cSq + 1) / dSq)))) ∧
      (|(1 / 4 + (1 - 1 / 4) * P.lambdaMin) ^ 2 - (9 / 40) ^ 2 * (1 - P.lambdaMin) ^ 2| ∈
        Set.Ioo (0.878 : ℝ) 0.879) ∧
      ∀ l ∈ Set.Ioo (0.189 : ℝ) (1 / 4),
        StochControlAdmissible (1 / 4) (1 / 4) l l ∧
        (∫ ω, Real.log |1 / 4 + l * ξ 0 ω + (1 - 1 / 4 - l * ξ 0 ω) * P.lambdaMin| ∂μ =
          (1 / 2 : ℝ) * Real.log |cSq - l ^ 2 * dSq|) ∧
        (∫ ω, Real.log |1 / 4 + l * ξ 0 ω + (1 - 1 / 4 - l * ξ 0 ω) * P.lambdaMin| ∂μ < 0) ∧
        ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
          ∀ (u₀ : Fin 2 → ℝ) (τ : (ℕ → ℝ) → WithTop ℕ),
            IsStoppingTime (stochFiltration ξ ξ
              rademacherDiag_noiseAssumptions2Joint.toNoiseAssumptions1.measurable_ξ
              rademacherDiag_noiseAssumptions2Joint.toNoiseAssumptions1.measurable_ξ) τ →
            (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
            (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
              ‖P.stochTrajectory (1 / 4) (1 / 4) l l ξ ξ u₀ ω k - P.equilibrium‖ < δ) →
            (∃ Ωγ, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
              ∀ ω ∈ Ωγ,
                (∀ m ≥ (τ ω).untopD 0,
                  ‖P.stochTrajectory (1 / 4) (1 / 4) l l ξ ξ u₀ ω m - P.equilibrium‖ ≤
                    η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
                Tendsto (fun m : ℕ ↦ P.stochTrajectory (1 / 4) (1 / 4) l l ξ ξ u₀ ω m)
                  atTop (𝓝 P.equilibrium)) ∧
            (∃ Ωγ1 n₀, MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
              ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
                ‖P.stochTrajectory (1 / 4) (1 / 4) l l ξ ξ u₀ ω m - P.equilibrium‖ ≤
                  η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  intro P cSq dSq ν_rad μ ξ
  have heig := RickerParams.example62_eigenvalues
  have hmin : P.lambdaMin = (-5 - √37) / 6 := heig.2.1
  have hmax : -1 < P.lambdaMax := heig.2.2.2.2.1.1
  obtain ⟨h37_lo, h37_hi⟩ := sqrt_37_bounds
  have h37_sq : √37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hcSq_eq : cSq = (23 + 3 * √37) / 32 := by
    dsimp [cSq]; rw [hmin]; ring_nf; rw [h37_sq]; ring
  have hdSq_eq : dSq = (79 + 11 * √37) / 18 := by
    dsimp [dSq]; rw [hmin]; ring_nf; rw [h37_sq]; ring
  have hcSq_mem : cSq ∈ Set.Ioo (1.2889 : ℝ) 1.2891 := by
    rw [hcSq_eq]; exact ⟨by linarith, by linarith⟩
  have hdSq_mem : dSq ∈ Set.Ioo (8.1060 : ℝ) 8.1063 := by
    rw [hdSq_eq]; exact ⟨by linarith, by linarith⟩
  have hd_pos : 0 < dSq := by linarith [hdSq_mem.1]
  have hlo_div : (cSq - 1) / dSq ∈ Set.Ioo (0.03563 : ℝ) 0.03570 := by
    refine ⟨(lt_div_iff₀ hd_pos).mpr (by nlinarith [hcSq_mem.1, hdSq_mem.2]),
      (div_lt_iff₀ hd_pos).mpr (by nlinarith [hcSq_mem.2, hdSq_mem.1])⟩
  have hhi_div : (cSq + 1) / dSq ∈ Set.Ioo (0.2823 : ℝ) 0.28245 := by
    refine ⟨(lt_div_iff₀ hd_pos).mpr (by nlinarith [hcSq_mem.1, hdSq_mem.2]),
      (div_lt_iff₀ hd_pos).mpr (by nlinarith [hcSq_mem.2, hdSq_mem.1])⟩
  have hlo_mem : √((cSq - 1) / dSq) ∈ Set.Ioo (0.1887 : ℝ) 0.1890 := by
    refine ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith [hlo_div.1]),
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hlo_div.2])⟩
  have hhi_mem : √((cSq + 1) / dSq) ∈ Set.Ioo (0.5313 : ℝ) 0.5315 := by
    refine ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith [hhi_div.1]),
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hhi_div.2])⟩
  have hiff : ∀ l ≥ 0, (|cSq - l ^ 2 * dSq| < 1 ↔
      l ∈ Set.Ioo (√((cSq - 1) / dSq)) (√((cSq + 1) / dSq))) := by
    intro l hl
    have hsq_iff : |cSq - l ^ 2 * dSq| < 1 ↔
        (cSq - 1) / dSq < l ^ 2 ∧ l ^ 2 < (cSq + 1) / dSq := by
      rw [abs_lt, lt_div_iff₀ hd_pos, div_lt_iff₀ hd_pos]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hsq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hl_pos : 0 < l := lt_of_le_of_ne hl fun h ↦ by
        rw [← h] at h1; norm_num at h1; linarith [hlo_div.1]
      exact ⟨(Real.sqrt_lt' hl_pos).mpr h1, (Real.lt_sqrt hl).mpr h2⟩
    · rintro ⟨h1, h2⟩
      have h1sq : √((cSq - 1) / dSq) ^ 2 < l ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
      have h2sq : l ^ 2 < √((cSq + 1) / dSq) ^ 2 :=
        pow_lt_pow_left₀ h2 hl (by norm_num)
      rw [Real.sq_sqrt (by linarith [hlo_div.1])] at h1sq
      rw [Real.sq_sqrt (by linarith [hhi_div.1])] at h2sq
      exact ⟨h1sq, h2sq⟩
  have h225 : |(1 / 4 + (1 - 1 / 4) * P.lambdaMin) ^ 2 -
      (9 / 40) ^ 2 * (1 - P.lambdaMin) ^ 2| ∈ Set.Ioo (0.878 : ℝ) 0.879 := by
    change |cSq - (9 / 40) ^ 2 * dSq| ∈ Set.Ioo (0.878 : ℝ) 0.879
    have hpos : 0 < cSq - (9 / 40) ^ 2 * dSq := by linarith [hcSq_mem.1, hdSq_mem.2]
    rw [abs_of_pos hpos]
    exact ⟨by linarith [hcSq_mem.1, hdSq_mem.2], by linarith [hcSq_mem.2, hdSq_mem.1]⟩
  refine ⟨hcSq_mem, hdSq_mem, hlo_mem, hhi_mem, hiff, h225, fun l hl ↦ ?_⟩
  have hctrl : StochControlAdmissible (1 / 4) (1 / 4) l l := by
    rw [stochControlAdmissible_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by linarith [hl.1], lt_min hl.2 (by linarith [hl.2])⟩,
      ⟨by linarith [hl.1], lt_min hl.2 (by linarith [hl.2])⟩⟩
  have hdiff_pos : 0 < cSq - l ^ 2 * dSq := by
    have hl2 : l ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [hl.1, hl.2]
    nlinarith [hcSq_mem.1, hdSq_mem.2, hl2]
  have hdiff_lt : cSq - l ^ 2 * dSq < 1 := by
    have hl2 : (0.189 : ℝ) ^ 2 < l ^ 2 := by nlinarith [hl.1]
    nlinarith [hcSq_mem.2, hdSq_mem.1, hl2]
  have hint_eq :
      ∫ ω, Real.log |1 / 4 + l * ξ 0 ω + (1 - 1 / 4 - l * ξ 0 ω) * P.lambdaMin| ∂μ =
        (1 / 2 : ℝ) * Real.log |cSq - l ^ 2 * dSq| := by
    let F : ℝ → ℝ := fun x ↦ Real.log |1 / 4 + l * x + (1 - 1 / 4 - l * x) * P.lambdaMin|
    have hF_meas : Measurable F := by unfold F; fun_prop
    change ∫ ω, F (ξ 0 ω) ∂μ = _
    rw [integral_rademacherDiag hF_meas]
    dsimp [F]
    set a := (1 / 4 + l * (-1 : ℝ) + (1 - 1 / 4 - l * (-1 : ℝ)) * P.lambdaMin)
    set b := (1 / 4 + l * (1 : ℝ) + (1 - 1 / 4 - l * (1 : ℝ)) * P.lambdaMin)
    have hmul_eq : a * b = cSq - l ^ 2 * dSq := by dsimp [a, b, cSq, dSq]; ring
    have ha_ne : a ≠ 0 := fun h ↦ by
      have h0 : a * b = 0 := by rw [h, zero_mul]
      linarith [hmul_eq]
    have hb_ne : b ≠ 0 := fun h ↦ by
      have h0 : a * b = 0 := by rw [h, mul_zero]
      linarith [hmul_eq]
    rw [← Real.log_mul (abs_ne_zero.mpr ha_ne) (abs_ne_zero.mpr hb_ne), ← abs_mul,
      hmul_eq]
    ring
  have hlog :
      ∫ ω, Real.log |1 / 4 + l * ξ 0 ω + (1 - 1 / 4 - l * ξ 0 ω) * P.lambdaMin| ∂μ < 0 := by
    rw [hint_eq, abs_of_pos hdiff_pos]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hdiff_pos hdiff_lt)
  refine ⟨hctrl, hint_eq, hlog, fun γ hγ ↦ ?_⟩
  exact P.thm_locKolm_equalControls_of_neg_one_lt_lambdaMax (LinearEquiv.refl ℝ (Fin 2 → ℝ))
    hmax hctrl rademacherDiag_noiseAssumptions2Joint.toNoiseAssumptions1 hlog hγ

/-- Contrast theorem at $(\alpha, \beta, \ell, \bar\ell) = (1/4, 1/4, 0.225, 0.225)$ on
`example61Params`: all three direct operator-norm conditions (`conjCLM eigenvectorEquiv.symm`,
spectral `l2OpNorm`, and maximum `linftyOpNorm`) have positive expected log-norm
(`∫ log ‖·‖ > 0`), whereas `thm_locKolm_equalControls_of_neg_one_lt_lambdaMax` succeeds via the
scalar log-eigenvalue integral. -/
theorem example62_opNorm_criteria_fail :
    let P := RickerParams.example61Params
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν_rad)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n))
    let e_eig := P.eigenvectorEquiv.symm
    let e₂ := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    let e_inf := LinearEquiv.refl ℝ (Fin 2 → ℝ)
    (0 < ∫ ω, Real.log ‖RickerParams.conjCLM e_eig
        (P.pbcJacobian (1 / 4 + 9 / 40 * ξ 0 ω) (1 / 4 + 9 / 40 * ξ 0 ω))‖ ∂μ) ∧
      (0 < ∫ ω, Real.log ‖RickerParams.conjCLM e₂
        (P.pbcJacobian (1 / 4 + 9 / 40 * ξ 0 ω) (1 / 4 + 9 / 40 * ξ 0 ω))‖ ∂μ) ∧
      (0 < ∫ ω, Real.log ‖RickerParams.conjCLM e_inf
        (P.pbcJacobian (1 / 4 + 9 / 40 * ξ 0 ω) (1 / 4 + 9 / 40 * ξ 0 ω))‖ ∂μ) := by
  intro P ν_rad μ ξ e_eig e₂ e_inf
  have heig := RickerParams.example62_eigenvalues
  have hmin : P.lambdaMin = (-5 - √37) / 6 := heig.2.1
  have hmax : P.lambdaMax = (-5 + √37) / 6 := heig.2.2.1
  obtain ⟨h37_lo, _⟩ := sqrt_37_bounds
  have hp : P.p = 7 / 3 := by
    have hr : P.r = 3 := by dsimp [P]; rw [RickerParams.example61Params_def]
    have hs : P.s = 5 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
    have ha : P.a = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
    have hb : P.b = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
    rw [RickerParams.p_def, hr, hs, ha, hb]; norm_num
  have hq : P.q = 4 / 3 := by
    have hr : P.r = 3 := by dsimp [P]; rw [RickerParams.example61Params_def]
    have hs : P.s = 5 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
    have ha : P.a = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
    have hb : P.b = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
    rw [RickerParams.q_def, hr, hs, ha, hb]; norm_num
  have ha : P.a = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
  have hb : P.b = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
  refine ⟨?_, ?_, ?_⟩
  · let F : ℝ → ℝ := fun x ↦ Real.log ‖RickerParams.conjCLM e_eig
      (P.pbcJacobian (1 / 4 + 9 / 40 * x) (1 / 4 + 9 / 40 * x))‖
    have hF_meas : Measurable F := by
      have hcont : Continuous fun x : ℝ ↦
          max |(1 / 4 + 9 / 40 * x) + (1 - (1 / 4 + 9 / 40 * x)) * P.lambdaMin|
            |(1 / 4 + 9 / 40 * x) + (1 - (1 / 4 + 9 / 40 * x)) * P.lambdaMax| := by fun_prop
      have hEq : F = fun x ↦ Real.log (max |(1 / 4 + 9 / 40 * x) +
          (1 - (1 / 4 + 9 / 40 * x)) * P.lambdaMin|
          |(1 / 4 + 9 / 40 * x) + (1 - (1 / 4 + 9 / 40 * x)) * P.lambdaMax|) := by
        ext x; dsimp [F, e_eig]; rw [diag_conjCLM_eigenvectorEquiv_symm_opNorm]
      rw [hEq]; exact Real.measurable_log.comp hcont.measurable
    change 0 < ∫ ω, F (ξ 0 ω) ∂μ
    rw [integral_rademacherDiag hF_meas]
    dsimp [F, e_eig]
    rw [diag_conjCLM_eigenvectorEquiv_symm_opNorm, diag_conjCLM_eigenvectorEquiv_symm_opNorm]
    have hm1 : (0.5697 : ℝ) < max |(1 / 4 + 9 / 40 * (1 : ℝ)) +
        (1 - (1 / 4 + 9 / 40 * 1)) * P.lambdaMin|
        |(1 / 4 + 9 / 40 * 1) + (1 - (1 / 4 + 9 / 40 * 1)) * P.lambdaMax| := by
      refine lt_max_of_lt_right ?_
      have hval : (1 / 4 + 9 / 40 * (1 : ℝ)) +
          (1 - (1 / 4 + 9 / 40 * 1)) * P.lambdaMax = (9 + 21 * √37) / 240 := by rw [hmax]; ring
      rw [hval, abs_of_pos (by linarith)]; linarith
    have hm2 : (1.7759 : ℝ) < max |(1 / 4 + 9 / 40 * (-1 : ℝ)) +
        (1 - (1 / 4 + 9 / 40 * (-1))) * P.lambdaMin|
        |(1 / 4 + 9 / 40 * (-1)) + (1 - (1 / 4 + 9 / 40 * (-1))) * P.lambdaMax| := by
      refine lt_max_of_lt_left ?_
      have hval : (1 / 4 + 9 / 40 * (-1 : ℝ)) +
          (1 - (1 / 4 + 9 / 40 * (-1))) * P.lambdaMin = -(189 + 39 * √37) / 240 := by
        rw [hmin]; ring
      rw [hval, abs_of_neg (by linarith)]; linarith
    have hl1 : Real.log (0.5697 : ℝ) < Real.log (max |(1 / 4 + 9 / 40 * (1 : ℝ)) +
        (1 - (1 / 4 + 9 / 40 * 1)) * P.lambdaMin|
        |(1 / 4 + 9 / 40 * 1) + (1 - (1 / 4 + 9 / 40 * 1)) * P.lambdaMax|) :=
      Real.log_lt_log (by norm_num) hm1
    have hl2 : Real.log (1.7759 : ℝ) < Real.log (max |(1 / 4 + 9 / 40 * (-1 : ℝ)) +
        (1 - (1 / 4 + 9 / 40 * (-1))) * P.lambdaMin|
        |(1 / 4 + 9 / 40 * (-1)) + (1 - (1 / 4 + 9 / 40 * (-1))) * P.lambdaMax|) :=
      Real.log_lt_log (by norm_num) hm2
    have hlog_pos : 0 < Real.log (0.5697 : ℝ) + Real.log (1.7759 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_pos (by norm_num)
    linarith
  · let F : ℝ → ℝ := fun x ↦ Real.log ‖RickerParams.conjCLM e₂
      (P.pbcJacobian (1 / 4 + 9 / 40 * x) (1 / 4 + 9 / 40 * x))‖
    have hF_meas : Measurable F :=
      ((P.continuous_log_norm_conjCLM_pbcJacobian e₂).comp
        (f := fun x : ℝ ↦ (1 / 4 + 9 / 40 * x, 1 / 4 + 9 / 40 * x)) (by fun_prop)).measurable
    change 0 < ∫ ω, F (ξ 0 ω) ∂μ
    rw [integral_rademacherDiag hF_meas]
    dsimp [F, e₂]
    simp only [RickerParams.norm_conjCLM_euclidean]
    rw [show (1 / 4 : ℝ) + 9 / 40 * (-1) = 1 / 40 by norm_num,
      show (1 / 4 : ℝ) + 9 / 40 * 1 = 19 / 40 by norm_num]
    have hl2_gt {κ lo : ℝ}
        (hc : (max (2 * lo - ((P.pbcJacobian κ κ)ᵀ * P.pbcJacobian κ κ).trace) 0) ^ 2 <
          ((P.pbcJacobian κ κ)ᵀ * P.pbcJacobian κ κ).trace ^ 2 -
            4 * ((P.pbcJacobian κ κ)ᵀ * P.pbcJacobian κ κ).det) :
        lo < (P.pbcJacobian κ κ).l2OpNorm ^ 2 := by
      rw [RickerParams.l2OpNorm_sq_fin_two]
      have h1 := (Real.lt_sqrt (le_max_right _ _)).mpr hc
      linarith [le_max_left (2 * lo - ((P.pbcJacobian κ κ)ᵀ * P.pbcJacobian κ κ).trace) 0]
    have hlo1 : (3.39 : ℝ) < (P.pbcJacobian (1 / 40) (1 / 40)).l2OpNorm ^ 2 := by
      refine hl2_gt ?_
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
    have hlo2 : (0.46 : ℝ) < (P.pbcJacobian (19 / 40) (19 / 40)).l2OpNorm ^ 2 := by
      refine hl2_gt ?_
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
    have hn1 : 0 < (P.pbcJacobian (1 / 40) (1 / 40)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg _) (by linarith)
    have hn2 : 0 < (P.pbcJacobian (19 / 40) (19 / 40)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg _) (by linarith)
    have hprod_gt : 1 ^ 2 < ((P.pbcJacobian (1 / 40) (1 / 40)).l2OpNorm *
        (P.pbcJacobian (19 / 40) (19 / 40)).l2OpNorm) ^ 2 := by
      rw [one_pow, mul_pow]; nlinarith
    have hmul_gt : 1 < (P.pbcJacobian (1 / 40) (1 / 40)).l2OpNorm *
        (P.pbcJacobian (19 / 40) (19 / 40)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hn1.le hn2.le) hprod_gt
    rw [← Real.log_mul hn1.ne' hn2.ne']
    exact div_pos (Real.log_pos hmul_gt) (by norm_num)
  · let F : ℝ → ℝ := fun x ↦ Real.log ‖RickerParams.conjCLM e_inf
      (P.pbcJacobian (1 / 4 + 9 / 40 * x) (1 / 4 + 9 / 40 * x))‖
    have hF_meas : Measurable F :=
      ((P.continuous_log_norm_conjCLM_pbcJacobian e_inf).comp
        (f := fun x : ℝ ↦ (1 / 4 + 9 / 40 * x, 1 / 4 + 9 / 40 * x)) (by fun_prop)).measurable
    change 0 < ∫ ω, F (ξ 0 ω) ∂μ
    rw [integral_rademacherDiag hF_meas]
    dsimp [F, e_inf]
    simp only [RickerParams.norm_conjCLM_refl]
    rw [show (1 / 4 : ℝ) + 9 / 40 * (-1) = 1 / 40 by norm_num,
      show (1 / 4 : ℝ) + 9 / 40 * 1 = 19 / 40 by norm_num,
      P.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      P.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num)]
    simp only [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
    norm_num
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    refine Real.log_pos ?_
    norm_num

end Example62EqualControls

section Example63HighReproduction

/-- Parameter set $(r, s, a, b) = (3, 4, 1/2, 2/5)$ (`p = 5/4`, `q = 7/2`). -/
noncomputable def RickerParams.example63Params : RickerParams :=
  ⟨3, 4, 1 / 2, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Definitional equation for `RickerParams.example63Params`. -/
theorem RickerParams.example63Params_def :
    RickerParams.example63Params =
      ⟨3, 4, 1 / 2, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩ := by rfl

/-- Thresholds and deterministic instability checks for `example63Params`
($r = 3, s = 4, a = 1/2, b = 2/5$):
1. Coexistence equilibrium $K = (5/4, 7/2) \ne (7/3, 4/3)$.
2. Global-stability thresholds satisfy $\tilde\alpha = 0$, $\rho_1 \in (0.462, 0.463)$,
   $\tilde\beta \in (0.778, 0.779)$, $\rho_2 \in (0.761, 0.762)$, with $\eta_2 = \tilde\beta > 1/2$
   and $\rho_2 > 1/2$.
3. Both $(0.3, 0.45)$ and $(0.35, 0.45)$ are deterministically unstable (`¬ condIFFPBC`,
   `¬ IsSchurStable`, `¬ IsDiscreteLyapunovStable`) with
   $\lambda_{\min}(0.3, 0.45) \in (-1.183, -1.182)$ and
   $\lambda_{\min}(0.35, 0.45) \in (-1.158, -1.157)$. -/
theorem example63_thresholds_and_instability :
    let P := RickerParams.example63Params
    P.p = 5 / 4 ∧ P.q = 7 / 2 ∧
      P.equilibrium = ![5 / 4, 7 / 2] ∧
      P.equilibrium ≠ ![7 / 3, 4 / 3] ∧
      P.tildeAlpha = 0 ∧
      P.rho1 ∈ Set.Ioo (0.462 : ℝ) 0.463 ∧
      P.tildeBeta ∈ Set.Ioo (0.778 : ℝ) 0.779 ∧
      P.rho2 ∈ Set.Ioo (0.761 : ℝ) 0.762 ∧
      (0.5 : ℝ) < P.rho2 ∧ (0.5 : ℝ) < P.tildeBeta ∧ (0.5 : ℝ) < P.eta2 ∧
      (P.pbcEigenvalueMin (3 / 10) (9 / 20) ∈ Set.Ioo (-1.183 : ℝ) (-1.182) ∧
        ¬ P.condIFFPBC (3 / 10) (9 / 20) ∧
        ¬ (P.pbcJacobian (3 / 10) (9 / 20)).IsSchurStable ∧
        ¬ Dynamics.IsDiscreteLyapunovStable (P.pbcMap (3 / 10) (9 / 20)) P.equilibrium) ∧
      (P.pbcEigenvalueMin (7 / 20) (9 / 20) ∈ Set.Ioo (-1.158 : ℝ) (-1.157) ∧
        ¬ P.condIFFPBC (7 / 20) (9 / 20) ∧
        ¬ (P.pbcJacobian (7 / 20) (9 / 20)).IsSchurStable ∧
        ¬ Dynamics.IsDiscreteLyapunovStable (P.pbcMap (7 / 20) (9 / 20)) P.equilibrium) := by
  intro P
  have hr : P.r = 3 := by dsimp [P]; rw [RickerParams.example63Params_def]
  have hs : P.s = 4 := by dsimp [P]; rw [RickerParams.example63Params_def]
  have ha : P.a = 1 / 2 := by dsimp [P]; rw [RickerParams.example63Params_def]
  have hb : P.b = 2 / 5 := by dsimp [P]; rw [RickerParams.example63Params_def]
  have hp : P.p = 5 / 4 := by rw [RickerParams.p_def, hr, hs, ha, hb]; norm_num
  have hq : P.q = 7 / 2 := by rw [RickerParams.q_def, hr, hs, ha, hb]; norm_num
  have heq : P.equilibrium = ![5 / 4, 7 / 2] := by
    ext i; fin_cases i <;> simp [hp, hq]
  have hne : P.equilibrium ≠ ![7 / 3, 4 / 3] := fun h ↦ by
    have h0 := congrFun h 0
    rw [heq] at h0; norm_num at h0
  have he1_lo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he2_lo : (7.3890 : ℝ) < Real.exp 2 := by rw [he2_eq]; nlinarith
  have he2_hi : Real.exp 2 < 7.3892 := by rw [he2_eq]; nlinarith
  have he3_eq : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he3_lo : (20.085 : ℝ) < Real.exp 3 := by rw [he3_eq]; nlinarith
  have he3_hi : Real.exp 3 < 20.086 := by rw [he3_eq]; nlinarith
  have hta : P.tildeAlpha = 0 := by
    rw [RickerParams.tildeAlpha_def, hr, hs, hb]
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (4 : ℝ) / (2 / 5) = 10 by norm_num]
    exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hrho1 : P.rho1 ∈ Set.Ioo (0.462 : ℝ) 0.463 := by
    rw [RickerParams.rho1_def, hr, show (3 : ℝ) - 2 = 1 by norm_num]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have htb : P.tildeBeta ∈ Set.Ioo (0.778 : ℝ) 0.779 := by
    rw [RickerParams.tildeBeta_def, hr, hs, ha]
    rw [show (4 : ℝ) - 1 = 3 by norm_num, show (3 : ℝ) / (1 / 2) = 6 by norm_num]
    have hdiv : (Real.exp 3 - 6) / (Real.exp 3 - 2) ∈ Set.Ioo (0.778 : ℝ) 0.779 :=
      ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
    rwa [max_eq_left (by linarith [hdiv.1])]
  have hrho2 : P.rho2 ∈ Set.Ioo (0.761 : ℝ) 0.762 := by
    rw [RickerParams.rho2_def, hs, show (4 : ℝ) - 2 = 2 by norm_num]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have heta2_gt : (0.5 : ℝ) < P.eta2 := by
    rw [RickerParams.eta2_def]; exact lt_max_of_lt_left (by linarith [htb.1])
  have hinstab {α β lo hi : ℝ} (hα : α < 1) (hβ : β < 1)
      (hlo : 2 - P.pAlpha α - P.qBeta β - 2 * hi <
        √((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β))
      (hhi : √((P.pAlpha α - P.qBeta β) ^ 2 + 4 * P.a * P.b * P.pAlpha α * P.qBeta β) <
        2 - P.pAlpha α - P.qBeta β - 2 * lo)
      (hG : P.G_fn (P.pAlpha α) (P.qBeta β) < 0) :
      P.pbcEigenvalueMin α β ∈ Set.Ioo lo hi ∧
        ¬ P.condIFFPBC α β ∧
        ¬ (P.pbcJacobian α β).IsSchurStable ∧
        ¬ Dynamics.IsDiscreteLyapunovStable (P.pbcMap α β) P.equilibrium := by
    have hlam : P.pbcEigenvalueMin α β ∈ Set.Ioo lo hi := by
      rw [RickerParams.pbcEigenvalueMin_def]; exact ⟨by linarith, by linarith⟩
    have hfail : ¬ P.condIFFPBC α β := fun h ↦ by
      rw [RickerParams.condIFFPBC_iff] at h; rw [RickerParams.G_fn_apply] at hG; linarith [h.2]
    exact ⟨hlam, hfail, (P.isSchurStable_pbcJacobian_iff hα hβ).not.mpr hfail,
      fun hlyap ↦ by linarith [(P.isDiscreteLyapunovStable_imp_G_fn_nonneg hα hβ hlyap).2]⟩
  have h1 := hinstab (α := 3 / 10) (β := 9 / 20) (lo := -1.183) (hi := -1.182)
    (by norm_num) (by norm_num)
    (by
      rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.lt_sqrt (by norm_num)).mpr (by norm_num))
    (by
      rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
    (by
      rw [RickerParams.G_fn_apply, RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      norm_num)
  have h2 := hinstab (α := 7 / 20) (β := 9 / 20) (lo := -1.158) (hi := -1.157)
    (by norm_num) (by norm_num)
    (by
      rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.lt_sqrt (by norm_num)).mpr (by norm_num))
    (by
      rw [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      refine (Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
    (by
      rw [RickerParams.G_fn_apply, RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
      norm_num)
  exact ⟨hp, hq, heq, hne, hta, hrho1, htb, hrho2,
    by linarith [hrho2.1], by linarith [htb.1], heta2_gt, h1, h2⟩

end Example63HighReproduction

section BoundaryCounterexample

/-- Boundary counterexample for strict initial positivity: on `RickerParams.example61Params`
($r = 3, s = 5/2, a = b = 1/2$), the controls $(\alpha, \beta, \ell, \bar\ell) =
(458/1000, 1/5, 1/100, 1/10)$ satisfy `StochGlobalCondition`, independent clamped Rademacher
noise satisfies `NoiseAssumptions2Joint` and `∫ log ‖J‖_∞ < 0`, and the boundary point
$u_0 = (p, 0)$ lies in $D_{\tilde\alpha, \tilde\beta}$ (with `u₀ ≥ 0`), yet `stochTrajectory`
has $u_{n, 1} = 0$ for all $n$ and fails to converge to $K$. -/
theorem thm_globstabst0_boundary_counterexample :
    ∃ (P : RickerParams) (α β l lbar : ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (ξ χ : ℕ → Ω → ℝ) (ν : Measure (ℝ × ℝ)) (μ : Measure Ω)
      (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (u₀ : Fin 2 → ℝ),
      P.tildeAlpha < P.rho1 ∧ P.tildeBeta < P.rho2 ∧
      P.StochGlobalCondition α β l lbar ∧
      NoiseAssumptions2Joint ξ χ ν μ ∧ IndepFun (ξ 0) (χ 0) μ ∧
      (∫ ω, Real.log ‖RickerParams.conjCLM e
        (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0) ∧
      (∀ i : Fin 2, 0 ≤ u₀ i) ∧ u₀ ∈ P.D P.tildeAlpha P.tildeBeta ∧
      (∀ ω n, P.stochTrajectory α β l lbar ξ χ u₀ ω n 1 = 0) ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium)) := by
  let P := RickerParams.example61Params
  have hr : P.r = 3 := by dsimp [P]; rw [RickerParams.example61Params_def]
  have hs : P.s = 5 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
  have ha : P.a = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
  have hb : P.b = 1 / 2 := by dsimp [P]; rw [RickerParams.example61Params_def]
  have hp : P.p = 7 / 3 := by rw [RickerParams.p_def, hr, hs, ha, hb]; norm_num
  have hq : P.q = 4 / 3 := by rw [RickerParams.q_def, hr, hs, ha, hb]; norm_num
  have he1_lo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he2_lo : (7.3890 : ℝ) < Real.exp 2 := by rw [he2_eq]; nlinarith
  have he2_hi : Real.exp 2 < 7.3892 := by rw [he2_eq]; nlinarith
  have hta : P.tildeAlpha ∈ Set.Ioo (0.443 : ℝ) 0.444 := by
    rw [RickerParams.tildeAlpha_def, hr, hs, hb]
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (5 / 2 : ℝ) / (1 / 2) = 5 by norm_num]
    have hdiv : (Real.exp 2 - 5) / (Real.exp 2 - 2) ∈ Set.Ioo (0.443 : ℝ) 0.444 :=
      ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
    rwa [max_eq_left (by linarith [hdiv.1])]
  have hrho1 : P.rho1 ∈ Set.Ioo (0.462 : ℝ) 0.463 := by
    rw [RickerParams.rho1_def, hr, show (3 : ℝ) - 2 = 1 by norm_num]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have hhalf_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hhalf_lo : (1.6487 : ℝ) < Real.exp (1 / 2) :=
    lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le (by rw [hhalf_sq]; linarith)
  have hhalf_hi : Real.exp (1 / 2) < 1.6488 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hhalf_sq]; linarith)
  have he32_eq : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have he32_lo : (4.4 : ℝ) < Real.exp (3 / 2) := by rw [he32_eq]; nlinarith
  have he32_hi : Real.exp (3 / 2) < 4.5 := by rw [he32_eq]; nlinarith
  have htb : P.tildeBeta = 0 := by
    rw [RickerParams.tildeBeta_def, hr, hs, ha]
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, show (3 : ℝ) / (1 / 2) = 6 by norm_num]
    exact max_eq_right (div_neg_of_neg_of_pos (by linarith) (by linarith)).le
  have hrho2 : P.rho2 ∈ Set.Ioo (0.2449 : ℝ) 0.2450 := by
    rw [RickerParams.rho2_def, hs, show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have hcond : P.StochGlobalCondition (458 / 1000) (1 / 5) (1 / 100) (1 / 10) := by
    rw [RickerParams.stochGlobalCondition_iff]
    exact ⟨⟨by linarith [hta.2, hrho1.2], by linarith [hrho1.1]⟩,
      ⟨by linarith [hrho1.2], lt_min (by linarith [hta.2]) (by norm_num)⟩,
      ⟨by linarith [htb, hrho2.2], by linarith [hrho2.1]⟩,
      ⟨by linarith [hrho2.2], lt_min (by linarith [htb]) (by norm_num)⟩⟩
  have hH1_eq : P.curlyH1 P.tildeAlpha = 5 := by
    have hta_lt : P.tildeAlpha < P.alpha2 := (P.tildeAlpha_mem_Ico (by rw [hr]; norm_num)).2
    rw [P.curlyH1_eq_H1_of_le (by rw [hr]; norm_num) hta_lt.le, RickerParams.H1_apply,
      RickerParams.tildeAlpha_def, hr, hs, hb]
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (5 / 2 : ℝ) / (1 / 2) = 5 by norm_num]
    have hdiv_pos : 0 < (Real.exp 2 - 5) / (Real.exp 2 - 2) :=
      div_pos (by linarith) (by linarith)
    rw [max_eq_left hdiv_pos.le]
    have hne : Real.exp 2 - 2 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hc2_zero : P.c2 P.tildeAlpha = 0 := by
    rw [RickerParams.c2_apply, hH1_eq, hs, hb]; norm_num
  have hc2_eq : P.underlineC2 P.tildeAlpha P.tildeBeta = 0 := by
    refine le_antisymm ?_ ?_
    · rw [P.underlineC2_apply]
      let S := Set.Icc 0 (P.curlyH1 P.tildeAlpha) ×ˢ
        Set.Icc (P.c2 P.tildeAlpha) (P.curlyH2 P.tildeBeta)
      have hcont : Continuous (fun z : ℝ × ℝ ↦ P.g P.tildeBeta z.1 z.2) := by
        simp only [RickerParams.g_def]; fun_prop
      have hbdd : BddBelow ((fun z : ℝ × ℝ ↦ P.g P.tildeBeta z.1 z.2) '' S) :=
        ((isCompact_Icc.prod isCompact_Icc).image hcont).bddBelow
      have hg0 : P.g P.tildeBeta P.p 0 = 0 := by rw [RickerParams.g_def, zero_mul]
      have hp_mem : P.p ∈ Set.Icc 0 (P.curlyH1 P.tildeAlpha) :=
        ⟨P.p_pos.le, le_trans P.p_lt_r.le (P.r_le_curlyH1 P.tildeAlpha)⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (P.c2 P.tildeAlpha) (P.curlyH2 P.tildeBeta) := by
        rw [hc2_zero]; exact ⟨le_rfl, (P.curlyH2_pos P.tildeBeta).le⟩
      exact (csInf_le hbdd ⟨(P.p, 0), ⟨hp_mem, h0_mem⟩, hg0⟩).trans_eq rfl
    · rw [P.underlineC2_apply]
      refine le_csInf ?_ ?_
      · exact ⟨P.g P.tildeBeta P.p (P.c2 P.tildeAlpha), (P.p, P.c2 P.tildeAlpha),
          ⟨⟨P.p_pos.le, le_trans P.p_lt_r.le (P.r_le_curlyH1 _)⟩,
            ⟨le_rfl, (P.c2_lt_curlyH2 _ _).le⟩⟩, rfl⟩
      · rintro _ ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
        simp only [RickerParams.g_def, htb]
        have hy0 : 0 ≤ y := by linarith [hc2_zero, hy.1]
        positivity
  let u₀ : Fin 2 → ℝ := ![P.p, 0]
  have hu₀_nn : ∀ i : Fin 2, 0 ≤ u₀ i := fun i ↦ by
    fin_cases i <;> simp [u₀, P.p_pos.le]
  have hu₀_mem : u₀ ∈ P.D P.tildeAlpha P.tildeBeta := by
    have hK := P.equilibrium_mem_D P.tildeAlpha P.tildeBeta
    rw [RickerParams.mem_D_iff] at hK ⊢
    refine ⟨?_, ?_⟩
    · simpa [u₀, RickerParams.equilibrium_zero] using hK.1
    · rw [hc2_eq]; simpa [u₀] using (P.curlyH2_pos P.tildeBeta).le
  let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
  let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
  let e_inf := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  have hnoise := rademacherProd_noiseAssumptions2Joint
  have hind := rademacherProd_indepFun 0
  have hlog :
      ∫ ω, Real.log ‖RickerParams.conjCLM e_inf
        (P.pbcJacobian (458 / 1000 + 1 / 100 * ξ 0 ω) (1 / 5 + 1 / 10 * χ 0 ω))‖ ∂μ < 0 := by
    let F : ℝ × ℝ → ℝ := fun q ↦ Real.log ‖RickerParams.conjCLM e_inf
      (P.pbcJacobian (458 / 1000 + 1 / 100 * q.1) (1 / 5 + 1 / 10 * q.2))‖
    have hF_cont : Continuous F :=
      (P.continuous_log_norm_conjCLM_pbcJacobian e_inf).comp
        (f := fun q : ℝ × ℝ ↦ (458 / 1000 + 1 / 100 * q.1, 1 / 5 + 1 / 10 * q.2)) (by fun_prop)
    change ∫ ω, F (ξ 0 ω, χ 0 ω) ∂μ < 0
    rw [integral_rademacherProd_of_continuous hF_cont]
    dsimp [F, e_inf]
    simp only [RickerParams.norm_conjCLM_refl]
    rw [show (458 / 1000 : ℝ) + 1 / 100 * (-1) = 448 / 1000 by norm_num,
      show (458 / 1000 : ℝ) + 1 / 100 * 1 = 468 / 1000 by norm_num,
      show (1 / 5 : ℝ) + 1 / 10 * (-1) = 1 / 10 by norm_num,
      show (1 / 5 : ℝ) + 1 / 10 * 1 = 3 / 10 by norm_num,
      P.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      P.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      P.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      P.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num)]
    simp only [RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]
    norm_num
    have hl1 : Real.log (233 / 250 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl2 : Real.log (431 / 500 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hzero : ∀ ω n,
      P.stochTrajectory (458 / 1000) (1 / 5) (1 / 100) (1 / 10) ξ χ u₀ ω n 1 = 0 := by
    intro ω n
    induction n with
    | zero => simp [u₀]
    | succ n ih => rw [RickerParams.stochTrajectory_succ, RickerParams.pbcMap_one,
        RickerParams.g_def, ih, zero_mul]
  have hnot_tend : ¬ (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ P.stochTrajectory (458 / 1000) (1 / 5) (1 / 100) (1 / 10) ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium)) := by
    intro hae
    have := hnoise.toNoiseAssumptions1.isProbabilityMeasure_left
    obtain ⟨ω, hω⟩ := hae.exists
    have ht1 : Tendsto (fun n : ℕ ↦
        P.stochTrajectory (458 / 1000) (1 / 5) (1 / 100) (1 / 10) ξ χ u₀ ω n 1)
        atTop (𝓝 (P.equilibrium 1)) := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hω
    simp only [hzero ω, RickerParams.equilibrium_one, hq] at ht1
    have heq0 : (4 / 3 : ℝ) = 0 := tendsto_nhds_unique ht1 tendsto_const_nhds
    norm_num at heq0
  exact ⟨P, 458 / 1000, 1 / 5, 1 / 100, 1 / 10, ℕ → ℝ × ℝ, inferInstance, ξ, χ, ν, μ,
    e_inf, u₀, by linarith [hta.2, hrho1.1], by linarith [htb, hrho2.1], hcond, hnoise, hind,
    hlog, hu₀_nn, hu₀_mem, hzero, hnot_tend⟩

end BoundaryCounterexample

end Papers.arxiv_2512_10919

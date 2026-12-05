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
public import Papers.arxiv_2504_06603.PoissonPerturbationLemmas
public import Papers.arxiv_2504_06603.CoupledVariance
public import PaperLib.Probability.MonteCarlo.Multilevel.Complexity
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Main Asymptotic Variance Bound and MLMC Complexity Implications (Section 4 & Appendix A)

Formalization of Lemma A.4 (`\label{lem:2}`), Corollary A.1 (`\label{cor:1}`), Theorem 4.1
(`\label{theo:main}`), and Section 4.2 multilevel Monte Carlo complexity bounds of Ajay Jasra
and Abylay Zhumekenov, *Asymptotic Variance in the Central Limit Theorem for Multilevel Markovian
Stochastic Approximation* (`arXiv:2504.06603`):

1. **Lemma A.4 (`deriv_h_level_sub_deriv_h_le`, `\label{lem:2}`)**: rate bound
   $|\partial_\theta h_l(\theta) - \partial_{\theta'} h(\theta')| \le C(\Delta_l^\beta +
   |\theta - \theta'|^\zeta)$ via the four-term decomposition $T_1 + \dots + T_4$.
2. **Corollary A.1 (`deriv_h_level_sub_deriv_h_prev_le`, `\label{cor:1}`)**: adjacent-level
   derivative difference bound $|\partial_\theta h_l(\theta) - \partial_{\theta'} h_{l-1}(\theta')|
   \le C(\Delta_l^\beta + |\theta - \theta'|^\zeta)$.
3. **Theorem 4.1 (`asymptoticVariance_le_general` and `asymptoticVariance_le`,
   `\label{theo:main}`)**: both the unconditional bound retaining
   $|dh_l/d\theta|^{-1}, |dh_{l-1}/d\theta|^{-1}$ and the $n=0$ difference
   $|H_{\theta_l^\star, l} - H_{\theta_l^\star, l-1}|_{V_{\theta_l^\star, l-1}^{1/2}}$, and the
   exact paper statement under uniform derivative non-degeneracy and level-rate bounds
   (`README.md#formalization-notes` Items 1 & 2).
4. **Section 4.2 (`asymptoticVariance_rate_bound`, `multilevel_msa_complexity_subcritical`,
   `multilevel_msa_complexity_critical`)**: variance rate
   $\Sigma_{\boldsymbol{\theta}_l^\star, l} = O(\Delta_l^{\min\{\alpha\zeta, \beta\}})$ and Giles
   MLMC complexity bounds $O(\varepsilon^{-2})$ and $O(\varepsilon^{-2} (\log \varepsilon)^2)$.

## Main declarations

* `Papers.«arxiv-2504.06603».deriv_h_level_sub_deriv_h_le`
* `Papers.«arxiv-2504.06603».deriv_h_level_sub_deriv_h_prev_le`
* `Papers.«arxiv-2504.06603».asymptoticVariance_le_general`
* `Papers.«arxiv-2504.06603».asymptoticVariance_le`
* `Papers.«arxiv-2504.06603».asymptoticVariance_rate_bound`
* `Papers.«arxiv-2504.06603».multilevel_msa_complexity_subcritical`
* `Papers.«arxiv-2504.06603».multilevel_msa_complexity_critical`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

/-! ### 1. Derivative Approximation Bounds (Lemma A.4 and Corollary A.1) -/

section DerivativeBounds

variable {X : Type*} [MeasurableSpace X]

/-- **Lemma A.4 (`\label{lem:2}`, Appendix A)**: under (A1)(5) and (A1)(7)–(10), there exists
$C > 0$ such that for all $(\theta, \theta', l) \in \mathbb{R}^2 \times \mathbb{N}_0$,
$$\left|\frac{\partial h_l(\theta)}{\partial \theta} -
\frac{\partial h(\theta')}{\partial \theta'}\right|
\le C\left(\Delta_l^\beta + |\theta - \theta'|^\zeta\right).$$ -/
theorem deriv_h_level_sub_deriv_h_le {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hpi_dH_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.HLevel t 0 x) θ - deriv (fun t ↦ M.H t x) θ) ∂(M.pi θ)| ≤
        hA1.C8 1 * (dyadicStep 0) ^ hA1.beta)
    (hdpi_H_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.piLevelDens t 0 x) θ * M.HLevel θ 0 x -
          deriv (fun t ↦ M.piDens t x) θ * M.H θ x) ∂M.refMeasure| ≤
        hA1.C9 * (dyadicStep 0) ^ hA1.beta)
    (hmeas_dH : ∀ θ l, Measurable (fun x ↦ deriv (fun t ↦ M.HLevel t l x) θ))
    (hint_dH_exact : ∀ θ, Integrable (fun x ↦ deriv (fun t ↦ M.H t x) θ) (M.pi θ))
    (hint_dpi_level : ∀ θ l,
      Integrable (fun x ↦ deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x) M.refMeasure)
    (hint_dpi_exact : ∀ θ,
      Integrable (fun x ↦ deriv (fun t ↦ M.piDens t x) θ * M.H θ x) M.refMeasure) :
    ∃ C > 0, ∀ (θ θ' : ℝ) (l : ℕ),
      |deriv (fun t ↦ M.hLevel t l) θ - deriv M.h θ'| ≤
        C * ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by
  have hr1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  set C₁ : ℝ := hA1.C5 ^ 2 * hA1.C7 1 + hA1.C8 1 + hA1.C9
  set C₂ : ℝ := 2 * hA1.C10
  set C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := by
    have hC2_pos : 0 < C₂ := by have := hA1.C10_pos; dsimp [C₂]; linarith
    exact lt_of_lt_of_le hC2_pos (le_max_right _ _)
  refine ⟨C, hC_pos, fun θ θ' l ↦ ?_⟩
  have := hA1.isMarkovKernel_K θ
  have := hA1.isMarkovKernel_KLevel θ l
  have := hA1.isProbabilityMeasure_pi θ
  have := hA1.isProbabilityMeasure_piLevel θ l
  obtain ⟨hVex_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_exact θ) hr1 (hA1.invariant_K θ)
  obtain ⟨hVl_pil, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ l) hr1 (hA1.invariant_KLevel θ l)
  have hVex1_pi : Integrable (hA1.V_exact θ) (M.pi θ) := by
    simpa only [Real.rpow_one] using hVex_pi
  have hVl1_pil : Integrable (hA1.V_level θ l) (M.piLevel θ l) := by
    simpa only [Real.rpow_one] using hVl_pil
  have hVex1_pil : Integrable (hA1.V_exact θ) (M.piLevel θ l) :=
    (hVl1_pil.const_mul hA1.C5).mono' (hA1.drift_exact θ).measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le x)).le]
        exact hV_exact_le θ l x)
  let T₁ : ℝ := ∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.piLevel θ l) -
    ∫ x, deriv (fun t ↦ M.H t x) θ ∂(M.pi θ)
  let T₂ : ℝ := ∫ x, (deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x -
    deriv (fun t ↦ M.piDens t x) θ * M.H θ x) ∂M.refMeasure
  let T₃ : ℝ := ∫ x, deriv (fun t ↦ M.H t x) θ ∂(M.pi θ) -
    ∫ x, deriv (fun t ↦ M.H t x) θ' ∂(M.pi θ')
  let T₄ : ℝ := ∫ x, (deriv (fun t ↦ M.piDens t x) θ * M.H θ x -
    deriv (fun t ↦ M.piDens t x) θ' * M.H θ' x) ∂M.refMeasure
  have hdecomp : deriv (fun t ↦ M.hLevel t l) θ - deriv M.h θ' = T₁ + T₂ + T₃ + T₄ := by
    rw [hA1.deriv_hLevel_eq θ l, hA1.deriv_h_eq θ']
    dsimp [T₁, T₂, T₃, T₄]
    rw [integral_sub (hint_dpi_level θ l) (hint_dpi_exact θ),
      integral_sub (hint_dpi_exact θ) (hint_dpi_exact θ')]
    ring
  have hdH_Vex : ∀ x, |deriv (fun t ↦ M.HLevel t l x) θ| ≤ hA1.C5 ^ 2 * hA1.V_exact θ x :=
    fun x ↦ by
      calc |deriv (fun t ↦ M.HLevel t l x) θ|
          ≤ hA1.C5 * hA1.V_level θ l x := hA1.dH_level_bound θ l x
        _ ≤ hA1.C5 * (hA1.C5 * hA1.V_exact θ x) :=
            mul_le_mul_of_nonneg_left (hA1.V_level_le_V_exact θ l x) hA1.C5_pos.le
        _ = hA1.C5 ^ 2 * hA1.V_exact θ x := by ring
  have hT1_bound : |T₁| ≤ (hA1.C5 ^ 2 * hA1.C7 1 + hA1.C8 1) * (dyadicStep l) ^ hA1.beta := by
    have hsplit1 : T₁ =
        (∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.piLevel θ l) -
          ∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.pi θ)) +
        (∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.pi θ) -
          ∫ x, deriv (fun t ↦ M.H t x) θ ∂(M.pi θ)) := by dsimp [T₁]; ring
    have h1a :
        |∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.piLevel θ l) -
          ∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.pi θ)| ≤
        hA1.C5 ^ 2 * hA1.C7 1 * (dyadicStep l) ^ hA1.beta := by
      have htv := abs_integral_sub_le_weightedTVDist
        (hVex1_pil.const_mul (hA1.C5 ^ 2)) (hVex1_pi.const_mul (hA1.C5 ^ 2))
        (hmeas_dH θ l) hdH_Vex
      rw [weightedTVDist_const_mul (sq_nonneg hA1.C5) hVex1_pil hVex1_pi] at htv
      have hconv1 : weightedTVDist (hA1.V_exact θ) (M.piLevel θ l) (M.pi θ) ≤
          hA1.C7 1 * (dyadicStep l) ^ hA1.beta := by
        simpa only [Real.rpow_one] using hA1.pi_level_conv 1 hr1 θ l
      calc |∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.piLevel θ l) -
              ∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.pi θ)|
          ≤ hA1.C5 ^ 2 * weightedTVDist (hA1.V_exact θ) (M.piLevel θ l) (M.pi θ) := htv
        _ ≤ hA1.C5 ^ 2 * (hA1.C7 1 * (dyadicStep l) ^ hA1.beta) :=
            mul_le_mul_of_nonneg_left hconv1 (sq_nonneg _)
        _ = hA1.C5 ^ 2 * hA1.C7 1 * (dyadicStep l) ^ hA1.beta := by ring
    have h1b :
        |∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.pi θ) -
          ∫ x, deriv (fun t ↦ M.H t x) θ ∂(M.pi θ)| ≤
        hA1.C8 1 * (dyadicStep l) ^ hA1.beta := by
      have hint_dHl : Integrable (fun x ↦ deriv (fun t ↦ M.HLevel t l x) θ) (M.pi θ) :=
        (hVex1_pi.const_mul (hA1.C5 ^ 2)).mono' (hmeas_dH θ l).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hdH_Vex x)
      rw [← integral_sub hint_dHl (hint_dH_exact θ)]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · exact hpi_dH_zero θ
      · exact hA1.pi_dH_conv 1 hr1 θ l hl
    rw [hsplit1]
    exact (abs_add_le _ _).trans ((add_le_add h1a h1b).trans_eq (by ring))
  have hT2_bound : |T₂| ≤ hA1.C9 * (dyadicStep l) ^ hA1.beta := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact hdpi_H_zero θ
    · exact hA1.dpi_H_conv θ l hl
  have hT3_bound : |T₃| ≤ hA1.C10 * |θ - θ'| ^ hA1.zeta := hA1.dH_pi_holder θ θ'
  have hT4_bound : |T₄| ≤ hA1.C10 * |θ - θ'| ^ hA1.zeta := hA1.dpi_H_holder θ θ'
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ - θ'| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  rw [hdecomp]
  calc |T₁ + T₂ + T₃ + T₄|
      ≤ |T₁ + T₂ + T₃| + |T₄| := abs_add_le _ _
    _ ≤ (|T₁ + T₂| + |T₃|) + |T₄| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|T₁| + |T₂|) + |T₃|) + |T₄| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ ((hA1.C5 ^ 2 * hA1.C7 1 + hA1.C8 1) * (dyadicStep l) ^ hA1.beta +
          hA1.C9 * (dyadicStep l) ^ hA1.beta +
          hA1.C10 * |θ - θ'| ^ hA1.zeta) + hA1.C10 * |θ - θ'| ^ hA1.zeta := by
        linarith
    _ = C₁ * (dyadicStep l) ^ hA1.beta + C₂ * |θ - θ'| ^ hA1.zeta := by
        dsimp [C₁, C₂]; ring
    _ ≤ C * (dyadicStep l) ^ hA1.beta + C * |θ - θ'| ^ hA1.zeta :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hth_nn)
    _ = C * ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by ring

/-- **Corollary A.1 (`\label{cor:1}`, Appendix A)**: under the hypotheses of Lemma A.4, there
exists $C > 0$ such that for all $(\theta, \theta', l) \in \mathbb{R}^2 \times \mathbb{N}$
($l \ge 1$),
$$\left|\frac{\partial h_l(\theta)}{\partial \theta} -
\frac{\partial h_{l-1}(\theta')}{\partial \theta'}\right| \le
C\left(\Delta_l^\beta + |\theta - \theta'|^\zeta\right).$$ -/
theorem deriv_h_level_sub_deriv_h_prev_le {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hpi_dH_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.HLevel t 0 x) θ - deriv (fun t ↦ M.H t x) θ) ∂(M.pi θ)| ≤
        hA1.C8 1 * (dyadicStep 0) ^ hA1.beta)
    (hdpi_H_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.piLevelDens t 0 x) θ * M.HLevel θ 0 x -
          deriv (fun t ↦ M.piDens t x) θ * M.H θ x) ∂M.refMeasure| ≤
        hA1.C9 * (dyadicStep 0) ^ hA1.beta)
    (hmeas_dH : ∀ θ l, Measurable (fun x ↦ deriv (fun t ↦ M.HLevel t l x) θ))
    (hint_dH_exact : ∀ θ, Integrable (fun x ↦ deriv (fun t ↦ M.H t x) θ) (M.pi θ))
    (hint_dpi_level : ∀ θ l,
      Integrable (fun x ↦ deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x) M.refMeasure)
    (hint_dpi_exact : ∀ θ,
      Integrable (fun x ↦ deriv (fun t ↦ M.piDens t x) θ * M.H θ x) M.refMeasure) :
    ∃ C > 0, ∀ (θ θ' : ℝ) (l : ℕ), 1 ≤ l →
      |deriv (fun t ↦ M.hLevel t l) θ - deriv (fun t ↦ M.hLevel t (l - 1)) θ'| ≤
        C * ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by
  obtain ⟨C₀, hC₀, hlem2⟩ := deriv_h_level_sub_deriv_h_le hA1 hV_exact_le hpi_dH_zero
    hdpi_H_zero hmeas_dH hint_dH_exact hint_dpi_level hint_dpi_exact
  set C : ℝ := C₀ * (1 + (2 : ℝ) ^ hA1.beta)
  refine ⟨C, mul_pos hC₀ (by have := Real.rpow_nonneg zero_le_two hA1.beta; linarith), ?_⟩
  intro θ θ' l hl
  have h1 := hlem2 θ θ l
  have h2 := hlem2 θ' θ (l - 1)
  have hzeta_ne : hA1.zeta ≠ 0 := by have := hA1.zeta_mem.1; linarith
  simp only [sub_self, abs_zero, Real.zero_rpow hzeta_ne, add_zero] at h1
  have hdy_prev : (dyadicStep (l - 1)) ^ hA1.beta =
      (2 : ℝ) ^ hA1.beta * (dyadicStep l) ^ hA1.beta := by
    have hstep_eq : dyadicStep (l - 1) = 2 * dyadicStep l := by
      rw [dyadicStep_def, dyadicStep_def]
      have hexp : -((l - 1 : ℕ) : ℤ) = 1 + -(l : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_one]
    rw [hstep_eq, Real.mul_rpow (by norm_num) (dyadicStep_pos l).le]
  have hth_symm : |θ' - θ| ^ hA1.zeta = |θ - θ'| ^ hA1.zeta := by rw [abs_sub_comm]
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ - θ'| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  have h2_nn : 0 ≤ (2 : ℝ) ^ hA1.beta := Real.rpow_nonneg zero_le_two _
  have hsplit : deriv (fun t ↦ M.hLevel t l) θ - deriv (fun t ↦ M.hLevel t (l - 1)) θ' =
      (deriv (fun t ↦ M.hLevel t l) θ - deriv M.h θ) -
        (deriv (fun t ↦ M.hLevel t (l - 1)) θ' - deriv M.h θ) := by ring
  rw [hsplit]
  calc |(deriv (fun t ↦ M.hLevel t l) θ - deriv M.h θ) -
          (deriv (fun t ↦ M.hLevel t (l - 1)) θ' - deriv M.h θ)|
      ≤ |deriv (fun t ↦ M.hLevel t l) θ - deriv M.h θ| +
          |deriv (fun t ↦ M.hLevel t (l - 1)) θ' - deriv M.h θ| := abs_sub _ _
    _ ≤ C₀ * (dyadicStep l) ^ hA1.beta +
          C₀ * ((dyadicStep (l - 1)) ^ hA1.beta + |θ' - θ| ^ hA1.zeta) :=
        add_le_add h1 h2
    _ = C₀ * ((1 + (2 : ℝ) ^ hA1.beta) * (dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by
        rw [hdy_prev, hth_symm]; ring
    _ ≤ C * ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by
        have hle : (1 + (2 : ℝ) ^ hA1.beta) * (dyadicStep l) ^ hA1.beta +
            |θ - θ'| ^ hA1.zeta ≤
            (1 + (2 : ℝ) ^ hA1.beta) *
              ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by
          nlinarith
        calc C₀ * ((1 + (2 : ℝ) ^ hA1.beta) * (dyadicStep l) ^ hA1.beta +
                |θ - θ'| ^ hA1.zeta)
            ≤ C₀ * ((1 + (2 : ℝ) ^ hA1.beta) *
                ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta)) :=
              mul_le_mul_of_nonneg_left hle hC₀.le
          _ = C * ((dyadicStep l) ^ hA1.beta + |θ - θ'| ^ hA1.zeta) := by
              dsimp [C]; ring

end DerivativeBounds

/-! ### 2. Main Theorem (Theorem 4.1) and MLMC Complexity Implications (Section 4.2) -/

section MainTheoremAndComplexity

variable {X : Type*} [MeasurableSpace X]

/-- **Unconditional Asymptotic Variance Bound (refining Theorem 4.1, `\label{theo:main}`)**:
under `(A1)(1)–(14)`, for any $(l, \theta_l^\star, \theta_{l-1}^\star) \in \mathbb{N} \times
\mathbb{R}^2$ ($l \ge 1$) with $a = \partial_\theta h_l(\theta_l^\star) \ne 0$,
$b = \partial_\theta h_{l-1}(\theta_{l-1}^\star) \ne 0$, $a + b \ne 0$, and
$|H_{\theta_l^\star, l}(x) - H_{\theta_l^\star, l-1}(x)| \le \Delta_H
V_{\theta_l^\star, l-1}(x)^{1/2}$,
$$\Sigma_{\boldsymbol{\theta}_l^\star, l} \le
C |(a + b)^{-1}| \max\{\pi_{\theta_l^\star, l}(V_{\theta_l^\star, l}),
\pi_{\theta_{l-1}^\star, l-1}(V_{\theta_{l-1}^\star, l-1})\}
\left((1 + |a|^{-1} + |b|^{-1} + \Delta_H)\Delta_l^\beta + \Delta_H +
(1 + |a|^{-1} + |b|^{-1})|\theta_l^\star - \theta_{l-1}^\star|^\zeta +
\check{\pi}_{\boldsymbol{\theta}_l^\star, l}(\mathcal{D}^2)^{1/2}\right).$$
See `README.md#formalization-notes` Items 1 & 2. -/
theorem asymptoticVariance_le_general {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2)) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 ((1 : ℝ) / 2) * (dyadicStep 0) ^ hA1.beta)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ hA1.C5 * hA1.V_level θ' l x)
    (hpi_dH_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.HLevel t 0 x) θ - deriv (fun t ↦ M.H t x) θ) ∂(M.pi θ)| ≤
        hA1.C8 1 * (dyadicStep 0) ^ hA1.beta)
    (hdpi_H_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.piLevelDens t 0 x) θ * M.HLevel θ 0 x -
          deriv (fun t ↦ M.piDens t x) θ * M.H θ x) ∂M.refMeasure| ≤
        hA1.C9 * (dyadicStep 0) ^ hA1.beta)
    (hmeas_dH : ∀ θ l, Measurable (fun x ↦ deriv (fun t ↦ M.HLevel t l x) θ))
    (hint_dH_exact : ∀ θ, Integrable (fun x ↦ deriv (fun t ↦ M.H t x) θ) (M.pi θ))
    (hint_dpi_level : ∀ θ l,
      Integrable (fun x ↦ deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x) M.refMeasure)
    (hint_dpi_exact : ∀ θ,
      Integrable (fun x ↦ deriv (fun t ↦ M.piDens t x) θ * M.H θ x) M.refMeasure)
    (hD_symm : ∀ x y, hA1.D y x ≤ hA1.D x y)
    (hD_sq_int : ∀ θ₁ θ₂ l, 1 ≤ l →
      Integrable (fun p : X × X ↦ (hA1.D p.1 p.2) ^ 2) (M.piCoupled (θ₁, θ₂) l)) :
    ∃ C > 0, ∀ (l : ℕ) (θ_fine θ_coarse : ℝ), 1 ≤ l →
      let a : ℝ := deriv (fun t ↦ M.hLevel t l) θ_fine
      let b : ℝ := deriv (fun t ↦ M.hLevel t (l - 1)) θ_coarse
      a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      ∀ {ΔH : ℝ}, 0 ≤ ΔH →
        (∀ x, |M.HLevel θ_fine l x - M.HLevel θ_fine (l - 1) x| ≤
          ΔH * (hA1.V_level θ_fine (l - 1) x) ^ ((1 : ℝ) / 2)) →
        let πc : Measure (X × X) := M.piCoupled (θ_fine, θ_coarse) l
        let Hhat_fine : X → ℝ :=
          poissonSol (M.KLevel θ_fine l) (M.piLevel θ_fine l) (M.HLevel θ_fine l)
        let Hhat_coarse : X → ℝ :=
          poissonSol (M.KLevel θ_coarse (l - 1)) (M.piLevel θ_coarse (l - 1))
            (M.HLevel θ_coarse (l - 1))
        let MV : ℝ := max (∫ x, hA1.V_level θ_fine l x ∂(M.piLevel θ_fine l))
          (∫ y, hA1.V_level θ_coarse (l - 1) y ∂(M.piLevel θ_coarse (l - 1)))
        asymptoticVariance a b (M.KLevel θ_fine l) (M.KLevel θ_coarse (l - 1)) πc
            Hhat_fine Hhat_coarse ≤
          C * |(a + b)⁻¹| * MV *
            ((1 + |a|⁻¹ + |b|⁻¹ + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
              (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
              Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
  obtain ⟨C_cor, hC_cor, hcor1⟩ := deriv_h_level_sub_deriv_h_prev_le hA1 hV_exact_le
    hpi_dH_zero hdpi_H_zero hmeas_dH hint_dH_exact hint_dpi_level hint_dpi_exact
  obtain ⟨C_av, hC_av, hav⟩ := coupled_Hhat_and_KHhat_bounds hA1 hV_exact_le hK0_conv
    hV_theta hD_symm hD_sq_int
  set C : ℝ := 4 * max (C_cor * C_av) C_av
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  refine ⟨C, hC_pos, fun l θ_fine θ_coarse hl ha hb hab ΔH hΔH hdiff_H ↦ ?_⟩
  dsimp only
  set a : ℝ := deriv (fun t ↦ M.hLevel t l) θ_fine
  set b : ℝ := deriv (fun t ↦ M.hLevel t (l - 1)) θ_coarse
  set πc : Measure (X × X) := M.piCoupled (θ_fine, θ_coarse) l
  set Hhat_fine : X → ℝ :=
    poissonSol (M.KLevel θ_fine l) (M.piLevel θ_fine l) (M.HLevel θ_fine l)
  set Hhat_coarse : X → ℝ :=
    poissonSol (M.KLevel θ_coarse (l - 1)) (M.piLevel θ_coarse (l - 1))
      (M.HLevel θ_coarse (l - 1))
  set KH_fine : X → ℝ := markovOpFun (M.KLevel θ_fine l) Hhat_fine
  set KH_coarse : X → ℝ := markovOpFun (M.KLevel θ_coarse (l - 1)) Hhat_coarse
  set MV : ℝ := max (∫ x, hA1.V_level θ_fine l x ∂(M.piLevel θ_fine l))
    (∫ y, hA1.V_level θ_coarse (l - 1) y ∂(M.piLevel θ_coarse (l - 1)))
  set I_fine : ℝ := ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (KH_fine p.1) ^ 2) ∂πc
  set I_coarse : ℝ := ∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - (KH_coarse p.2) ^ 2) ∂πc
  set I_cross : ℝ := ∫ p : X × X,
    (Hhat_fine p.1 * Hhat_coarse p.2 - KH_fine p.1 * KH_coarse p.2) ∂πc
  obtain ⟨hIf, hIc, hH1, hH2, hKH1, hKH2⟩ := hav θ_fine θ_coarse l hl hΔH hdiff_H
  have hMV_nn : 0 ≤ MV :=
    le_trans
      (integral_nonneg fun x ↦ (zero_lt_one.trans_le ((hA1.drift_level θ_fine l).one_le x)).le)
      (le_max_left _ _)
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ_fine - θ_coarse| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) := Real.sqrt_nonneg _
  set rate : ℝ := (dyadicStep l) ^ hA1.beta + ΔH + |θ_fine - θ_coarse| ^ hA1.zeta +
    Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)
  have hrate_nn : 0 ≤ rate := by dsimp [rate]; linarith
  have hr_half : ((1 : ℝ) / 2) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have := hA1.isMarkovKernel_KLevel θ_fine l
  have := hA1.isMarkovKernel_KLevel θ_coarse (l - 1)
  have := hA1.isProbabilityMeasure_piLevel θ_fine l
  have := hA1.isProbabilityMeasure_piLevel θ_coarse (l - 1)
  have := hA1.isProbabilityMeasure_piCoupled (θ_fine, θ_coarse) l hl
  obtain ⟨CF_sup, _, hsup⟩ := abs_poissonSol_H_le hA1
  obtain ⟨hV1_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ_fine l) hr1 (hA1.invariant_KLevel θ_fine l)
  obtain ⟨hV2_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ_coarse (l - 1)) hr1
      (hA1.invariant_KLevel θ_coarse (l - 1))
  have hV1_pi' : Integrable (hA1.V_level θ_fine l) (M.piLevel θ_fine l) := by
    simpa only [Real.rpow_one] using hV1_pi
  have hV2_pi' : Integrable (hA1.V_level θ_coarse (l - 1)) (M.piLevel θ_coarse (l - 1)) := by
    simpa only [Real.rpow_one] using hV2_pi
  have hV1_int : Integrable (fun p : X × X ↦ hA1.V_level θ_fine l p.1) πc :=
    integrable_fst_comp (by rw [piCoupled_fst_eq hA1 θ_fine θ_coarse hl]; exact hV1_pi')
  have hV2_int : Integrable (fun p : X × X ↦ hA1.V_level θ_coarse (l - 1) p.2) πc :=
    integrable_snd_comp (by rw [piCoupled_snd_eq hA1 θ_fine θ_coarse hl]; exact hV2_pi')
  have hhalf_sq : ∀ (θ : ℝ) (k : ℕ) (x : X),
      ((hA1.V_level θ k x) ^ ((1 : ℝ) / 2)) ^ 2 = hA1.V_level θ k x := fun θ k x ↦ by
    rw [← Real.rpow_natCast ((hA1.V_level θ k x) ^ _),
      ← Real.rpow_mul (zero_lt_one.trans_le ((hA1.drift_level θ k).one_le x)).le]
    norm_num
  have hHf_sq : Integrable (fun p : X × X ↦ (Hhat_fine p.1) ^ 2) πc :=
    (hV1_int.const_mul (CF_sup ^ 2)).mono'
      (((measurable_poissonSol (hA1.measurable_HLevel θ_fine l)).comp measurable_fst).pow_const
        _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc (Hhat_fine p.1) ^ 2 = |Hhat_fine p.1| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ_fine l p.1) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hsup θ_fine l p.1).1 2
          _ = CF_sup ^ 2 * hA1.V_level θ_fine l p.1 := by rw [mul_pow, hhalf_sq])
  have hHc_sq : Integrable (fun p : X × X ↦ (Hhat_coarse p.2) ^ 2) πc :=
    (hV2_int.const_mul (CF_sup ^ 2)).mono'
      (((measurable_poissonSol (hA1.measurable_HLevel θ_coarse (l - 1))).comp
        measurable_snd).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc (Hhat_coarse p.2) ^ 2 = |Hhat_coarse p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ_coarse (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hsup θ_coarse (l - 1) p.2).1 2
          _ = CF_sup ^ 2 * hA1.V_level θ_coarse (l - 1) p.2 := by rw [mul_pow, hhalf_sq])
  have hKHf_sq : Integrable (fun p : X × X ↦ (KH_fine p.1) ^ 2) πc :=
    (hV1_int.const_mul (CF_sup ^ 2)).mono'
      ((((measurable_poissonSol
        (hA1.measurable_HLevel θ_fine l)).stronglyMeasurable.integral_kernel.measurable).comp
        measurable_fst).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc (KH_fine p.1) ^ 2 = |KH_fine p.1| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ_fine l p.1) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hsup θ_fine l p.1).2 2
          _ = CF_sup ^ 2 * hA1.V_level θ_fine l p.1 := by rw [mul_pow, hhalf_sq])
  have hKHc_sq : Integrable (fun p : X × X ↦ (KH_coarse p.2) ^ 2) πc :=
    (hV2_int.const_mul (CF_sup ^ 2)).mono'
      ((((measurable_poissonSol (hA1.measurable_HLevel θ_coarse
        (l - 1))).stronglyMeasurable.integral_kernel.measurable).comp
        measurable_snd).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc (KH_coarse p.2) ^ 2 = |KH_coarse p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ_coarse (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hsup θ_coarse (l - 1) p.2).2 2
          _ = CF_sup ^ 2 * hA1.V_level θ_coarse (l - 1) p.2 := by rw [mul_pow, hhalf_sq])
  have hH_prod : Integrable (fun p : X × X ↦ Hhat_fine p.1 * Hhat_coarse p.2) πc :=
    ((hHf_sq.add hHc_sq).div_const 2).mono'
      (((measurable_poissonSol (hA1.measurable_HLevel θ_fine l)).comp measurable_fst).mul
        ((measurable_poissonSol (hA1.measurable_HLevel θ_coarse (l - 1))).comp
          measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul]
        have hsq : 0 ≤ (|Hhat_fine p.1| - |Hhat_coarse p.2|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Hhat_fine p.1), sq_abs (Hhat_coarse p.2)])
  have hKH_prod : Integrable (fun p : X × X ↦ KH_fine p.1 * KH_coarse p.2) πc :=
    ((hKHf_sq.add hKHc_sq).div_const 2).mono'
      ((((measurable_poissonSol
        (hA1.measurable_HLevel θ_fine l)).stronglyMeasurable.integral_kernel.measurable).comp
        measurable_fst).mul
        (((measurable_poissonSol (hA1.measurable_HLevel θ_coarse
          (l - 1))).stronglyMeasurable.integral_kernel.measurable).comp
          measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul]
        have hsq : 0 ≤ (|KH_fine p.1| - |KH_coarse p.2|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (KH_fine p.1), sq_abs (KH_coarse p.2)])
  have hT4_fine : |-I_fine + I_cross| ≤ 2 * C_av * MV * rate := by
    have heq : -I_fine + I_cross =
        -(∫ p : X × X, ((Hhat_fine p.1) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc) +
        (∫ p : X × X, ((KH_fine p.1) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc) := by
      dsimp [I_fine, I_cross]
      rw [integral_sub hHf_sq hKHf_sq, integral_sub hH_prod hKH_prod,
        integral_sub hHf_sq hH_prod, integral_sub hKHf_sq hKH_prod]
      ring
    rw [heq]
    calc |-(∫ p : X × X, ((Hhat_fine p.1) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc) +
            (∫ p : X × X, ((KH_fine p.1) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc)|
        ≤ |-(∫ p : X × X, ((Hhat_fine p.1) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc)| +
            |∫ p : X × X, ((KH_fine p.1) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc| :=
          abs_add_le _ _
      _ = |∫ p : X × X, ((Hhat_fine p.1) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc| +
            |∫ p : X × X, ((KH_fine p.1) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc| := by
          rw [abs_neg]
      _ ≤ C_av * MV * rate + C_av * MV * rate := add_le_add hH1 hKH1
      _ = 2 * C_av * MV * rate := by ring
  have hT4_coarse : |-I_coarse + I_cross| ≤ 2 * C_av * MV * rate := by
    have heq : -I_coarse + I_cross =
        -(∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc) +
        (∫ p : X × X, ((KH_coarse p.2) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc) := by
      dsimp [I_coarse, I_cross]
      rw [integral_sub hHc_sq hKHc_sq, integral_sub hH_prod hKH_prod,
        integral_sub hHc_sq hH_prod, integral_sub hKHc_sq hKH_prod]
      ring
    rw [heq]
    calc |-(∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc) +
            (∫ p : X × X, ((KH_coarse p.2) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc)|
        ≤ |-(∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc)| +
            |∫ p : X × X, ((KH_coarse p.2) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc| :=
          abs_add_le _ _
      _ = |∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - Hhat_fine p.1 * Hhat_coarse p.2) ∂πc| +
            |∫ p : X × X, ((KH_coarse p.2) ^ 2 - KH_fine p.1 * KH_coarse p.2) ∂πc| := by
          rw [abs_neg]
      _ ≤ C_av * MV * rate + C_av * MV * rate := add_le_add hH2 hKH2
      _ = 2 * C_av * MV * rate := by ring
  have hdiff_ab : |a - b| ≤ C_cor * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta) :=
    hcor1 θ_fine θ_coarse l hl
  have hT3_fine : |((a + b)⁻¹ - (2 * a)⁻¹) * I_fine| ≤
      (C_cor * C_av) * |(a + b)⁻¹| * MV *
        (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) := by
    have hid : (a + b)⁻¹ - (2 * a)⁻¹ = (a - b) * (a + b)⁻¹ * (2 * a)⁻¹ := by
      field_simp [hab, ha]; ring
    rw [hid, abs_mul, abs_mul, abs_mul]
    have h2a : |(2 * a)⁻¹| ≤ |a|⁻¹ := by
      rw [abs_inv, abs_mul, Nat.abs_ofNat]
      exact inv_anti₀ (abs_pos.mpr ha) (by linarith [abs_nonneg a])
    calc |a - b| * |(a + b)⁻¹| * |(2 * a)⁻¹| * |I_fine|
        ≤ (C_cor * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) *
            |(a + b)⁻¹| * |a|⁻¹ * (C_av * MV) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hdiff_ab (abs_nonneg _)) h2a
            (abs_nonneg _) (by positivity)) hIf (abs_nonneg _) (by positivity)
      _ = (C_cor * C_av) * |(a + b)⁻¹| * MV *
            (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) := by ring
  have hT3_coarse : |((a + b)⁻¹ - (2 * b)⁻¹) * I_coarse| ≤
      (C_cor * C_av) * |(a + b)⁻¹| * MV *
        (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) := by
    have hid : (a + b)⁻¹ - (2 * b)⁻¹ = (b - a) * (a + b)⁻¹ * (2 * b)⁻¹ := by
      field_simp [hab, hb]; ring
    rw [hid, abs_mul, abs_mul, abs_mul, abs_sub_comm b a]
    have h2b : |(2 * b)⁻¹| ≤ |b|⁻¹ := by
      rw [abs_inv, abs_mul, Nat.abs_ofNat]
      exact inv_anti₀ (abs_pos.mpr hb) (by linarith [abs_nonneg b])
    calc |a - b| * |(a + b)⁻¹| * |(2 * b)⁻¹| * |I_coarse|
        ≤ (C_cor * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) *
            |(a + b)⁻¹| * |b|⁻¹ * (C_av * MV) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hdiff_ab (abs_nonneg _)) h2b
            (abs_nonneg _) (by positivity)) hIc (abs_nonneg _) (by positivity)
      _ = (C_cor * C_av) * |(a + b)⁻¹| * MV *
            (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) := by ring
  have hT1_bound : |-((2 * a)⁻¹) * I_fine + (a + b)⁻¹ * I_cross| ≤
      (C_cor * C_av) * |(a + b)⁻¹| * MV *
        (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
      (2 * C_av) * |(a + b)⁻¹| * MV * rate := by
    rw [T1_eq_T3_add_T4]
    calc _ ≤ |((a + b)⁻¹ - (2 * a)⁻¹) * I_fine| + |(a + b)⁻¹ * (-I_fine + I_cross)| :=
          abs_add_le _ _
      _ = |((a + b)⁻¹ - (2 * a)⁻¹) * I_fine| + |(a + b)⁻¹| * |-I_fine + I_cross| := by
          rw [abs_mul (a + b)⁻¹]
      _ ≤ _ := add_le_add hT3_fine
          ((mul_le_mul_of_nonneg_left hT4_fine (abs_nonneg _)).trans_eq (by ring))
  have hT2_bound : |-((2 * b)⁻¹) * I_coarse + (a + b)⁻¹ * I_cross| ≤
      (C_cor * C_av) * |(a + b)⁻¹| * MV *
        (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
      (2 * C_av) * |(a + b)⁻¹| * MV * rate := by
    rw [add_comm a b, T1_eq_T3_add_T4, add_comm b a]
    calc _ ≤ |((a + b)⁻¹ - (2 * b)⁻¹) * I_coarse| + |(a + b)⁻¹ * (-I_coarse + I_cross)| :=
          abs_add_le _ _
      _ = |((a + b)⁻¹ - (2 * b)⁻¹) * I_coarse| + |(a + b)⁻¹| * |-I_coarse + I_cross| := by
          rw [abs_mul (a + b)⁻¹]
      _ ≤ _ := add_le_add hT3_coarse
          ((mul_le_mul_of_nonneg_left hT4_coarse (abs_nonneg _)).trans_eq (by ring))
  set K₀ : ℝ := max (C_cor * C_av) C_av
  have hK0_1 : C_cor * C_av ≤ K₀ := le_max_left _ _
  have hK0_2 : C_av ≤ K₀ := le_max_right _ _
  have hK0_nn : 0 ≤ K₀ := le_trans hC_av.le hK0_2
  have hab_inv_nn : 0 ≤ |(a + b)⁻¹| := abs_nonneg _
  have ha_inv_nn : 0 ≤ |a|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hb_inv_nn : 0 ≤ |b|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hsum_inner :
      (C_cor * C_av) * |(a + b)⁻¹| * MV *
          (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
        (2 * C_av) * |(a + b)⁻¹| * MV * rate +
        ((C_cor * C_av) * |(a + b)⁻¹| * MV *
            (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
          (2 * C_av) * |(a + b)⁻¹| * MV * rate) ≤
      (4 * K₀) * |(a + b)⁻¹| * MV *
        ((1 + |a|⁻¹ + |b|⁻¹ + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
          (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
    have h1 : (C_cor * C_av) * (|(a + b)⁻¹| * MV *
        (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta))) ≤
        K₀ * (|(a + b)⁻¹| * MV *
        (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta))) :=
      mul_le_mul_of_nonneg_right hK0_1 (by positivity)
    have h2 : (C_cor * C_av) * (|(a + b)⁻¹| * MV *
        (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta))) ≤
        K₀ * (|(a + b)⁻¹| * MV *
        (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta))) :=
      mul_le_mul_of_nonneg_right hK0_1 (by positivity)
    have h3 : (2 * C_av) * (|(a + b)⁻¹| * MV * rate) ≤
        (2 * K₀) * (|(a + b)⁻¹| * MV * rate) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : 0 ≤ K₀ * |(a + b)⁻¹| * MV *
        ((|a|⁻¹ + |b|⁻¹) * (ΔH + Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc))) := by
      positivity
    have h1' : (C_cor * C_av) * |(a + b)⁻¹| * MV *
        (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) ≤
        K₀ * |(a + b)⁻¹| * MV *
        (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) := by
      simpa only [mul_assoc] using h1
    have h2' : (C_cor * C_av) * |(a + b)⁻¹| * MV *
        (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) ≤
        K₀ * |(a + b)⁻¹| * MV *
        (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) := by
      simpa only [mul_assoc] using h2
    have h3' : (2 * C_av) * |(a + b)⁻¹| * MV * rate ≤
        (2 * K₀) * |(a + b)⁻¹| * MV * rate := by
      simpa only [mul_assoc] using h3
    calc _ ≤ K₀ * |(a + b)⁻¹| * MV *
            (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
          (2 * K₀) * |(a + b)⁻¹| * MV * rate +
          (K₀ * |(a + b)⁻¹| * MV *
              (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
            (2 * K₀) * |(a + b)⁻¹| * MV * rate) :=
          add_le_add (add_le_add h1' h3') (add_le_add h2' h3')
      _ = K₀ * |(a + b)⁻¹| * MV *
            ((4 + |a|⁻¹ + |b|⁻¹) * (dyadicStep l) ^ hA1.beta + 4 * ΔH +
              (4 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
              4 * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
          dsimp [rate]; ring
      _ ≤ (4 * K₀) * |(a + b)⁻¹| * MV *
            ((1 + |a|⁻¹ + |b|⁻¹ + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
              (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
              Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
          calc _ ≤ K₀ * |(a + b)⁻¹| * MV *
                  (4 * ((1 + |a|⁻¹ + |b|⁻¹ + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
                    (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
                    Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have : 0 ≤ 3 * (|a|⁻¹ + |b|⁻¹) * (dyadicStep l) ^ hA1.beta := by positivity
                have : 0 ≤ 3 * (|a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta := by positivity
                have : 0 ≤ 4 * ΔH * (dyadicStep l) ^ hA1.beta := by positivity
                linarith
            _ = _ := by ring
  calc asymptoticVariance a b (M.KLevel θ_fine l) (M.KLevel θ_coarse (l - 1)) πc
          Hhat_fine Hhat_coarse
      ≤ |asymptoticVariance a b (M.KLevel θ_fine l) (M.KLevel θ_coarse (l - 1)) πc
          Hhat_fine Hhat_coarse| := le_abs_self _
    _ = |(-((2 * a)⁻¹) * I_fine + (a + b)⁻¹ * I_cross) +
          (-((2 * b)⁻¹) * I_coarse + (a + b)⁻¹ * I_cross)| := by
        rw [asymptoticVariance_eq_T1_add_T2]
    _ ≤ |-((2 * a)⁻¹) * I_fine + (a + b)⁻¹ * I_cross| +
          |-((2 * b)⁻¹) * I_coarse + (a + b)⁻¹ * I_cross| := abs_add_le _ _
    _ ≤ (C_cor * C_av) * |(a + b)⁻¹| * MV *
          (|a|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
        (2 * C_av) * |(a + b)⁻¹| * MV * rate +
        ((C_cor * C_av) * |(a + b)⁻¹| * MV *
            (|b|⁻¹ * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta)) +
          (2 * C_av) * |(a + b)⁻¹| * MV * rate) := add_le_add hT1_bound hT2_bound
    _ ≤ (4 * K₀) * |(a + b)⁻¹| * MV *
          ((1 + |a|⁻¹ + |b|⁻¹ + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
            (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := hsum_inner
    _ = C * |(a + b)⁻¹| * MV *
          ((1 + |a|⁻¹ + |b|⁻¹ + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
            (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by dsimp [C, K₀]

/-- **Theorem 4.1 (`\label{theo:main}`, Section 4.1)**: under `(A1)(1)–(14)`, uniform derivative
non-degeneracy $|\partial_\theta h_l(\theta_l^\star)| \ge c_h > 0$, and the level-rate bound
$|H_{\theta_l^\star, l} - H_{\theta_l^\star, l-1}|_{V_{\theta_l^\star, l-1}^{1/2}} \le
C_H \Delta_l^\beta$, there exists $C > 0$ such that for all
$(l, \theta_l^\star, \theta_{l-1}^\star) \in \mathbb{N} \times \mathbb{R}^2$ ($l \ge 1$),
$$\Sigma_{\boldsymbol{\theta}_l^\star, l} \le
C \left|\left(\frac{dh_l(\theta_l^\star)}{d\theta} +
\frac{dh_{l-1}(\theta_{l-1}^\star)}{d\theta}\right)^{-1}\right|
\max\{\pi_{\theta_l^\star, l}(V_{\theta_l^\star, l}),
\pi_{\theta_{l-1}^\star, l-1}(V_{\theta_{l-1}^\star, l-1})\}
\left(\Delta_l^\beta + |\theta_l^\star - \theta_{l-1}^\star|^\zeta +
\check{\pi}_{\boldsymbol{\theta}_l^\star, l}(\mathcal{D}^2)^{1/2}\right).$$ -/
theorem asymptoticVariance_le {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2)) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 ((1 : ℝ) / 2) * (dyadicStep 0) ^ hA1.beta)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ hA1.C5 * hA1.V_level θ' l x)
    (hpi_dH_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.HLevel t 0 x) θ - deriv (fun t ↦ M.H t x) θ) ∂(M.pi θ)| ≤
        hA1.C8 1 * (dyadicStep 0) ^ hA1.beta)
    (hdpi_H_zero : ∀ θ,
      |∫ x, (deriv (fun t ↦ M.piLevelDens t 0 x) θ * M.HLevel θ 0 x -
          deriv (fun t ↦ M.piDens t x) θ * M.H θ x) ∂M.refMeasure| ≤
        hA1.C9 * (dyadicStep 0) ^ hA1.beta)
    (hmeas_dH : ∀ θ l, Measurable (fun x ↦ deriv (fun t ↦ M.HLevel t l x) θ))
    (hint_dH_exact : ∀ θ, Integrable (fun x ↦ deriv (fun t ↦ M.H t x) θ) (M.pi θ))
    (hint_dpi_level : ∀ θ l,
      Integrable (fun x ↦ deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x) M.refMeasure)
    (hint_dpi_exact : ∀ θ,
      Integrable (fun x ↦ deriv (fun t ↦ M.piDens t x) θ * M.H θ x) M.refMeasure)
    (hD_symm : ∀ x y, hA1.D y x ≤ hA1.D x y)
    (hD_sq_int : ∀ θ₁ θ₂ l, 1 ≤ l →
      Integrable (fun p : X × X ↦ (hA1.D p.1 p.2) ^ 2) (M.piCoupled (θ₁, θ₂) l))
    {ch CH : ℝ} (hch : 0 < ch) (hCH : 0 ≤ CH)
    (hH_diff_rate : ∀ θ l, 1 ≤ l → ∀ x,
      |M.HLevel θ l x - M.HLevel θ (l - 1) x| ≤
        CH * (dyadicStep l) ^ hA1.beta * (hA1.V_level θ (l - 1) x) ^ ((1 : ℝ) / 2)) :
    ∃ C > 0, ∀ (l : ℕ) (θ_fine θ_coarse : ℝ), 1 ≤ l →
      let a : ℝ := deriv (fun t ↦ M.hLevel t l) θ_fine
      let b : ℝ := deriv (fun t ↦ M.hLevel t (l - 1)) θ_coarse
      ch ≤ |a| → ch ≤ |b| → a + b ≠ 0 →
      let πc : Measure (X × X) := M.piCoupled (θ_fine, θ_coarse) l
      let Hhat_fine : X → ℝ :=
        poissonSol (M.KLevel θ_fine l) (M.piLevel θ_fine l) (M.HLevel θ_fine l)
      let Hhat_coarse : X → ℝ :=
        poissonSol (M.KLevel θ_coarse (l - 1)) (M.piLevel θ_coarse (l - 1))
          (M.HLevel θ_coarse (l - 1))
      let MV : ℝ := max (∫ x, hA1.V_level θ_fine l x ∂(M.piLevel θ_fine l))
        (∫ y, hA1.V_level θ_coarse (l - 1) y ∂(M.piLevel θ_coarse (l - 1)))
      asymptoticVariance a b (M.KLevel θ_fine l) (M.KLevel θ_coarse (l - 1)) πc
          Hhat_fine Hhat_coarse ≤
        C * |(a + b)⁻¹| * MV *
          ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
  obtain ⟨C₀, hC₀, hgen⟩ := asymptoticVariance_le_general hA1 hV_exact_le hK0_conv hV_theta
    hpi_dH_zero hdpi_H_zero hmeas_dH hint_dH_exact hint_dpi_level hint_dpi_exact hD_symm hD_sq_int
  set K_mult : ℝ := 1 + 2 * ch⁻¹ + CH * (1 + (dyadicStep 0) ^ hA1.beta)
  have hK_pos : 0 < K_mult := by
    have : 0 < ch⁻¹ := inv_pos.mpr hch
    have : 0 ≤ CH * (1 + (dyadicStep 0) ^ hA1.beta) :=
      mul_nonneg hCH (by have := Real.rpow_nonneg (dyadicStep_pos 0).le hA1.beta; linarith)
    dsimp [K_mult]; linarith
  refine ⟨C₀ * K_mult, mul_pos hC₀ hK_pos, fun l θ_fine θ_coarse hl ha_ge hb_ge hab ↦ ?_⟩
  dsimp only
  set a : ℝ := deriv (fun t ↦ M.hLevel t l) θ_fine
  set b : ℝ := deriv (fun t ↦ M.hLevel t (l - 1)) θ_coarse
  have ha : a ≠ 0 := abs_pos.mp (lt_of_lt_of_le hch ha_ge)
  have hb : b ≠ 0 := abs_pos.mp (lt_of_lt_of_le hch hb_ge)
  have hainv : |a|⁻¹ ≤ ch⁻¹ := inv_anti₀ hch ha_ge
  have hbinv : |b|⁻¹ ≤ ch⁻¹ := inv_anti₀ hch hb_ge
  have hΔH_nn : 0 ≤ CH * (dyadicStep l) ^ hA1.beta :=
    mul_nonneg hCH (Real.rpow_nonneg (dyadicStep_pos l).le _)
  have hstep_le : dyadicStep l ≤ dyadicStep 0 := by
    rw [dyadicStep_def, dyadicStep_def]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have hdy_le0 : (dyadicStep l) ^ hA1.beta ≤ (dyadicStep 0) ^ hA1.beta :=
    Real.rpow_le_rpow (dyadicStep_pos l).le hstep_le hA1.beta_pos.le
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ_fine - θ_coarse| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ Real.sqrt (∫ p : X × X,
      (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ_fine, θ_coarse) l)) := Real.sqrt_nonneg _
  have hMV_nn : 0 ≤ max (∫ x, hA1.V_level θ_fine l x ∂(M.piLevel θ_fine l))
      (∫ y, hA1.V_level θ_coarse (l - 1) y ∂(M.piLevel θ_coarse (l - 1))) :=
    le_trans
      (integral_nonneg fun x ↦ (zero_lt_one.trans_le ((hA1.drift_level θ_fine l).one_le x)).le)
      (le_max_left _ _)
  have hinner :
      (1 + |a|⁻¹ + |b|⁻¹ + CH * (dyadicStep l) ^ hA1.beta) * (dyadicStep l) ^ hA1.beta +
          CH * (dyadicStep l) ^ hA1.beta +
          (1 + |a|⁻¹ + |b|⁻¹) * |θ_fine - θ_coarse| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ_fine, θ_coarse) l)) ≤
        K_mult * ((dyadicStep l) ^ hA1.beta + |θ_fine - θ_coarse| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ_fine, θ_coarse) l))) := by
    have h2 : 1 + |a|⁻¹ + |b|⁻¹ ≤ K_mult := by
      dsimp [K_mult]
      have : 0 ≤ CH * (1 + (dyadicStep 0) ^ hA1.beta) :=
        mul_nonneg hCH (by have := Real.rpow_nonneg (dyadicStep_pos 0).le hA1.beta; linarith)
      linarith
    have h3 : 1 ≤ K_mult := by
      dsimp [K_mult]
      have : 0 < ch⁻¹ := inv_pos.mpr hch
      have : 0 ≤ CH * (1 + (dyadicStep 0) ^ hA1.beta) :=
        mul_nonneg hCH (by have := Real.rpow_nonneg (dyadicStep_pos 0).le hA1.beta; linarith)
      linarith
    have h2K : (1 + |a|⁻¹ + |b|⁻¹ + CH * (dyadicStep l) ^ hA1.beta) * (dyadicStep l) ^ hA1.beta +
        CH * (dyadicStep l) ^ hA1.beta ≤
        K_mult * (dyadicStep l) ^ hA1.beta := by
      calc (1 + |a|⁻¹ + |b|⁻¹ + CH * (dyadicStep l) ^ hA1.beta) * (dyadicStep l) ^ hA1.beta +
              CH * (dyadicStep l) ^ hA1.beta
          = (1 + |a|⁻¹ + |b|⁻¹ + CH * (dyadicStep l) ^ hA1.beta + CH) *
              (dyadicStep l) ^ hA1.beta := by ring
        _ ≤ (1 + 2 * ch⁻¹ + CH * (dyadicStep 0) ^ hA1.beta + CH) *
              (dyadicStep l) ^ hA1.beta :=
            mul_le_mul_of_nonneg_right
              (by have := mul_le_mul_of_nonneg_left hdy_le0 hCH; linarith) hdy_nn
        _ = K_mult * (dyadicStep l) ^ hA1.beta := by dsimp [K_mult]; ring
    nlinarith
  exact (hgen l θ_fine θ_coarse hl ha hb hab hΔH_nn (hH_diff_rate θ_fine l hl)).trans
    ((mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (mul_nonneg hC₀.le (abs_nonneg _)) hMV_nn)).trans_eq
      (by ring))

/-- **Asymptotic Variance Rate Bound (Section 4.2, `main.tex:828–834`)**: when the prefactor
$|(dh_l/d\theta + dh_{l-1}/d\theta)^{-1}| \max\{\pi_{\theta_l^\star, l}(V_{\theta_l^\star, l}),
\pi_{\theta_{l-1}^\star, l-1}(V_{\theta_{l-1}^\star, l-1})\}$ is bounded by $C_{\mathrm{pre}}$,
$|\theta_l^\star - \theta_{l-1}^\star|^\zeta \le C_\theta \Delta_l^{\alpha \zeta}$, and
$\check{\pi}_{\boldsymbol{\theta}_l^\star, l}(\mathcal{D}^2) \le C_{\mathcal{D}}
\Delta_l^{2\beta}$, the asymptotic variance decays at rate
$$\Sigma_{\boldsymbol{\theta}_l^\star, l} \le C \, \Delta_l^{\min\{\alpha\zeta, \beta\}} =
C \, 2^{-\min\{\alpha\zeta, \beta\} l}.$$ -/
theorem asymptoticVariance_rate_bound {α β ζ : ℝ}
    {C_main C_pre C_th C_D : ℝ}
    (hC_main : 0 < C_main) (hC_pre : 0 < C_pre) (hC_th : 0 ≤ C_th) (hC_D : 0 ≤ C_D)
    {Sigma pre th_diff D_sq : ℕ → ℝ}
    (hSigma : ∀ l, 1 ≤ l →
      Sigma l ≤ C_main * pre l * ((dyadicStep l) ^ β + th_diff l + Real.sqrt (D_sq l)))
    (hpre : ∀ l, 1 ≤ l → 0 ≤ pre l ∧ pre l ≤ C_pre)
    (hth : ∀ l, 1 ≤ l → 0 ≤ th_diff l ∧ th_diff l ≤ C_th * (dyadicStep l) ^ (α * ζ))
    (hD : ∀ l, 1 ≤ l → 0 ≤ D_sq l ∧ D_sq l ≤ C_D * (dyadicStep l) ^ (2 * β)) :
    ∃ C > 0, ∀ l : ℕ, 1 ≤ l →
      Sigma l ≤ C * (2 : ℝ) ^ (-min (α * ζ) β * (l : ℝ)) := by
  set C : ℝ := C_main * C_pre * (1 + C_th + Real.sqrt C_D)
  refine ⟨C, mul_pos (mul_pos hC_main hC_pre) (by have := Real.sqrt_nonneg C_D; linarith), ?_⟩
  intro l hl
  have hstep_pos : 0 < dyadicStep l := dyadicStep_pos l
  have hstep_le1 : dyadicStep l ≤ 1 := dyadicStep_le_one l
  have hstep_rpow : ∀ r : ℝ, (dyadicStep l) ^ r = (2 : ℝ) ^ (-r * (l : ℝ)) := fun r ↦ by
    rw [dyadicStep_def, ← Real.rpow_intCast (2 : ℝ) (-(l : ℤ)),
      ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have hmin_le1 : min (α * ζ) β ≤ α * ζ := min_le_left _ _
  have hmin_le2 : min (α * ζ) β ≤ β := min_le_right _ _
  have hrpow_az : (dyadicStep l) ^ (α * ζ) ≤ (dyadicStep l) ^ (min (α * ζ) β) :=
    Real.rpow_le_rpow_of_exponent_ge hstep_pos hstep_le1 hmin_le1
  have hrpow_b : (dyadicStep l) ^ β ≤ (dyadicStep l) ^ (min (α * ζ) β) :=
    Real.rpow_le_rpow_of_exponent_ge hstep_pos hstep_le1 hmin_le2
  have hsq_dy : Real.sqrt ((dyadicStep l) ^ (2 * β)) = (dyadicStep l) ^ β := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hstep_pos.le]
    congr 1; ring
  have hD_sqrt : Real.sqrt (D_sq l) ≤ Real.sqrt C_D * (dyadicStep l) ^ β := by
    calc Real.sqrt (D_sq l)
        ≤ Real.sqrt (C_D * (dyadicStep l) ^ (2 * β)) := Real.sqrt_le_sqrt (hD l hl).2
      _ = Real.sqrt C_D * Real.sqrt ((dyadicStep l) ^ (2 * β)) := Real.sqrt_mul hC_D _
      _ = Real.sqrt C_D * (dyadicStep l) ^ β := by rw [hsq_dy]
  have hinner : (dyadicStep l) ^ β + th_diff l + Real.sqrt (D_sq l) ≤
      (1 + C_th + Real.sqrt C_D) * (dyadicStep l) ^ (min (α * ζ) β) := by
    have hth_le : th_diff l ≤ C_th * (dyadicStep l) ^ (min (α * ζ) β) :=
      (hth l hl).2.trans (mul_le_mul_of_nonneg_left hrpow_az hC_th)
    have hD_le : Real.sqrt (D_sq l) ≤ Real.sqrt C_D * (dyadicStep l) ^ (min (α * ζ) β) :=
      hD_sqrt.trans (mul_le_mul_of_nonneg_left hrpow_b (Real.sqrt_nonneg C_D))
    linarith
  have hinner_nn : 0 ≤ (dyadicStep l) ^ β + th_diff l + Real.sqrt (D_sq l) := by
    have := Real.rpow_nonneg hstep_pos.le β
    have := (hth l hl).1
    have := Real.sqrt_nonneg (D_sq l)
    linarith
  calc Sigma l
      ≤ C_main * pre l * ((dyadicStep l) ^ β + th_diff l + Real.sqrt (D_sq l)) := hSigma l hl
    _ ≤ C_main * C_pre * ((dyadicStep l) ^ β + th_diff l + Real.sqrt (D_sq l)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpre l hl).2 hC_main.le) hinner_nn
    _ ≤ C_main * C_pre * ((1 + C_th + Real.sqrt C_D) * (dyadicStep l) ^ (min (α * ζ) β)) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hC_main.le hC_pre.le)
    _ = C * (2 : ℝ) ^ (-min (α * ζ) β * (l : ℝ)) := by
        rw [hstep_rpow]; dsimp [C]; ring

/-- **Multilevel MSA Complexity — Subcritical Regime $\min\{\alpha\zeta, \beta\} > \kappa$
(Section 4.2, `main.tex:843`)**: when bias decays as $O(\Delta_l^\alpha)$ with
$\alpha \ge \min\{\min\{\alpha\zeta, \beta\}, \kappa\} / 2$, level-$l$ variance satisfies
$V_l \le c_2 \Delta_l^{\min\{\alpha\zeta, \beta\}}$, and single-sample cost satisfies
$C_l \le c_3 \Delta_l^{-\kappa}$, there exist level depth $L$ and sample counts $m_l \ge 1$
achieving theoretical MSE $< \varepsilon^2$ at total cost $O(\varepsilon^{-2})$. -/
theorem multilevel_msa_complexity_subcritical {α β ζ κ c₁ c₂ c₃ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hsub : κ < min (α * ζ) β)
    (hα_min : min (min (α * ζ) β) κ / 2 ≤ α) {V C B : ℕ → ℝ}
    (hV : ∀ l, 0 ≤ V l ∧ V l ≤ c₂ * (2 : ℝ) ^ (-min (α * ζ) β * (l : ℝ)))
    (hC : ∀ l, 0 ≤ C l ∧ C l ≤ c₃ * (2 : ℝ) ^ (κ * (l : ℝ)))
    (hB : ∀ l, |B l| ≤ c₁ * (2 : ℝ) ^ (-α * (l : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ l ≤ L, 1 ≤ m l) ∧
          mlmcTheoreticalMSE (L + 1) (fun l ↦ (m l : ℝ)) V (B L) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun l ↦ (m l : ℝ)) C ≤ c₄ * ε ^ (-(2 : ℝ)) := by
  obtain ⟨c₄, hc₄, hbounds⟩ := giles_mlmc_complexity_bounds hα hκ hα_min hV hC hB
  refine ⟨c₄, hc₄, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm, hmse, hcost⟩ := hbounds ε hε
  rw [gilesCostFactor_of_lt α hsub] at hcost
  exact ⟨L, m, hm, hmse, hcost⟩

/-- **Multilevel MSA Complexity — Critical Regime $\min\{\alpha\zeta, \beta\} = \kappa$
(Section 4.2, `main.tex:843–844`)**: when $\min\{\alpha\zeta, \beta\} = \kappa$, the same
multilevel MSA allocation achieves theoretical MSE $< \varepsilon^2$ at total cost
$O(\varepsilon^{-2} (\log \varepsilon)^2)$. -/
theorem multilevel_msa_complexity_critical {α β ζ κ c₁ c₂ c₃ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (heq : min (α * ζ) β = κ)
    (hα_min : min (min (α * ζ) β) κ / 2 ≤ α) {V C B : ℕ → ℝ}
    (hV : ∀ l, 0 ≤ V l ∧ V l ≤ c₂ * (2 : ℝ) ^ (-min (α * ζ) β * (l : ℝ)))
    (hC : ∀ l, 0 ≤ C l ∧ C l ≤ c₃ * (2 : ℝ) ^ (κ * (l : ℝ)))
    (hB : ∀ l, |B l| ≤ c₁ * (2 : ℝ) ^ (-α * (l : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ l ≤ L, 1 ≤ m l) ∧
          mlmcTheoreticalMSE (L + 1) (fun l ↦ (m l : ℝ)) V (B L) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun l ↦ (m l : ℝ)) C ≤
            c₄ * (ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2) := by
  obtain ⟨c₄, hc₄, hbounds⟩ := giles_mlmc_complexity_bounds hα hκ hα_min hV hC hB
  refine ⟨c₄, hc₄, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm, hmse, hcost⟩ := hbounds ε hε
  rw [gilesCostFactor_of_eq α heq] at hcost
  exact ⟨L, m, hm, hmse, hcost⟩

end MainTheoremAndComplexity

end Papers.arxiv_2504_06603

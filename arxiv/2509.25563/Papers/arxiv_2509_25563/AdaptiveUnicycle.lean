module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstić, "Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization",
   arXiv:2509.25563, https://arxiv.org/abs/2509.25563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25563.PolarUnicycle
public import Papers.arxiv_2509_25563.LegendreFenchel
import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Adaptive Unicycle Stabilization under Unknown Input Coefficients (Section VI & Theorem 2)

This module formalizes Section VI (Eqs. `(20)`–`(33)` and Theorem 2) of Kim, Todorovski, and
Krstić (*Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization*,
`arXiv:2509.25563v1`) under standard Lean axioms:

- **Adaptive unicycle dynamics, control laws, and update laws (Eqs. `(20)`–`(28)`)**:
  - Unknown-coefficient plant right-hand side `adaptivePlantRhs := perturbedPlantRhs`
    with unknown positive gains $b_1, b_2 > 0$.
  - Certainty-equivalence inverse optimal controls `adaptForwardVel` (Eq. `(21)`) and
    `adaptSteerRate` (Eq. `(22)`), estimation errors `paramErr b epsHat = 1 / b - epsHat`, and
    the exact $\dot{V}$ identity `adapt_globalCLF_deriv_identity` (Eq. `(23)`).
  - Differentiable $\mathcal{K}_\infty \cap C^1([0, \infty))$ normalization `IsC1ClassKInf n n'`
    (instantiated for linear normalization $n(V) = n_0 V$ with $n_0 > 0$), normalized adaptive CLF
    `adaptiveCLF` (Eq. `(24)`), parameter update laws `adaptUpdate1` and `adaptUpdate2`
    (Eqs. `(26)`–`(27)`), and the dissipation identity `hasDerivWithinAt_adaptiveCLF_comp`
    (Eqs. `(25)` & `(28)`).
- **Theorem 2 (`theorem2_overshoot_bound`, `theorem2_state_convergence`, Eqs. `(29)`–`(33)`)**:
  - Forward invariance of $\{\rho > 0\}$ (`adaptiveCLF_forward_invariant_rho`), sublevel decay
    `adaptiveCLF_le_init` (Eq. `(29)`), explicit $\mathcal{K}_\infty$ overshoot bound
    `theorem2_overshoot_bound` (and its quadratic-linear instantiation
    `theorem2_overshoot_bound_quadratic_linear`), global state regulation $\Xi(t) \to 0$ as
    $t \to \infty$ proved via Barbalat's lemma under strict positivity $n' > 0$ on $(0, \infty)$,
    and wrong-sign initial gain robustness (`theorem2_wrong_sign_initial_gain`) for
    $\hat{\varepsilon}_1(0) < 0$, $\hat{\varepsilon}_2(0) < 0$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open MeasureTheory Set Filter Topology

/-! ### Adaptive Unicycle Dynamics, Control Laws, and Adaptive CLF (Eqs. `(20)`–`(28)`) -/

/-- Right-hand side $(b_1 v) g_1(\Xi) + (b_2 \omega) g_2$ of the polar unicycle model with
unknown positive input coefficients $b_1, b_2 > 0$ (Eqs. `(20a)`–`(20c)`), reusing
`perturbedPlantRhs` from `PolarUnicycle.lean`. -/
noncomputable abbrev adaptivePlantRhs := perturbedPlantRhs

theorem adaptivePlantRhs_def (b₁ b₂ : ℝ) (Ξ : PolarState) (v ω : ℝ) :
    adaptivePlantRhs b₁ b₂ Ξ v ω = (b₁ * v) • vecField1 Ξ + (b₂ * ω) • vecField2 := rfl

theorem rho_adaptivePlantRhs (b₁ b₂ : ℝ) (Ξ : PolarState) (v ω : ℝ) :
    rho (adaptivePlantRhs b₁ b₂ Ξ v ω) = -(b₁ * v) * Real.cos (gamma Ξ) :=
  rho_perturbedPlantRhs b₁ b₂ Ξ v ω

theorem adaptivePlantRhs_eq_desingularizedRhs {b₁ b₂ : ℝ} {Ξ : PolarState}
    (hρ : rho Ξ ≠ 0) (v ω : ℝ) :
    adaptivePlantRhs b₁ b₂ Ξ v ω = desingularizedRhs Ξ (b₁ * v / rho Ξ) (b₂ * ω) :=
  perturbedPlantRhs_eq_desingularizedRhs hρ v ω

/-- Adaptive forward-velocity control law $v = -\hat{\varepsilon}_1 \rho L_{\bar{g}_1}V(\Xi)$
(Eq. `(21)`). -/
noncomputable def adaptForwardVel (Ξ : PolarState) (epsHat1 : ℝ) : ℝ :=
  -epsHat1 * rho Ξ * lieDerivBarG1 Ξ

/-- Adaptive angular-velocity control law $\omega = -\hat{\varepsilon}_2 L_{g_2}V(\Xi)$
(Eq. `(22)`). -/
noncomputable def adaptSteerRate (Ξ : PolarState) (epsHat2 : ℝ) : ℝ := -epsHat2 * lieDerivG2 Ξ

theorem adaptForwardVel_div_rho {Ξ : PolarState} (hρ : rho Ξ ≠ 0) (epsHat1 : ℝ) :
    adaptForwardVel Ξ epsHat1 / rho Ξ = -epsHat1 * lieDerivBarG1 Ξ := by
  rw [adaptForwardVel, mul_right_comm, mul_div_cancel_right₀ _ hρ]

/-- Parameter estimation error $\tilde{\varepsilon}_i = 1/b_i - \hat{\varepsilon}_i$. -/
noncomputable def paramErr (b epsHat : ℝ) : ℝ := 1 / b - epsHat

@[simp] theorem paramErr_inv (b : ℝ) : paramErr b b⁻¹ = 0 := by simp [paramErr]

theorem paramErr_one_div (b : ℝ) : paramErr b (1 / b) = 0 := sub_self (1 / b)

theorem one_sub_mul_paramErr {b : ℝ} (hb : b ≠ 0) (epsHat : ℝ) :
    1 - b * paramErr b epsHat = b * epsHat := by rw [paramErr, mul_sub, mul_one_div_cancel hb]; ring

theorem hasDerivAt_paramErr {epsHat : ℝ → ℝ} {epsHat' t : ℝ} (b : ℝ)
    (hepsHat : HasDerivAt epsHat epsHat' t) :
    HasDerivAt (fun s ↦ paramErr b (epsHat s)) (-epsHat') t := by
  simpa [paramErr] using (hasDerivAt_const t (1 / b)).fun_sub hepsHat

theorem hasDerivWithinAt_paramErr {epsHat : ℝ → ℝ} {epsHat' : ℝ} {s : Set ℝ} {t : ℝ} (b : ℝ)
    (hepsHat : HasDerivWithinAt epsHat epsHat' s t) :
    HasDerivWithinAt (fun u ↦ paramErr b (epsHat u)) (-epsHat') s t := by
  simpa [paramErr] using (hasDerivWithinAt_const t s (1 / b)).fun_sub hepsHat

/-- Exact derivative identity Eq. `(23)` for $V$ under the adaptive control laws `(21)`–`(22)`:
$$\dot{V} = -(L_{\bar{g}_1}V)^2 (1 - b_1 \tilde{\varepsilon}_1) -
  (L_{g_2}V)^2 (1 - b_2 \tilde{\varepsilon}_2).$$ -/
theorem adapt_globalCLF_deriv_identity {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {Ξ : PolarState} (hρ : rho Ξ ≠ 0) (epsHat1 epsHat2 : ℝ) :
    lieDerivBarG1 Ξ * (b₁ * adaptForwardVel Ξ epsHat1 / rho Ξ) +
      lieDerivG2 Ξ * (b₂ * adaptSteerRate Ξ epsHat2) =
    -(lieDerivBarG1 Ξ) ^ 2 * (1 - b₁ * paramErr b₁ epsHat1) -
      (lieDerivG2 Ξ) ^ 2 * (1 - b₂ * paramErr b₂ epsHat2) := by
  rw [one_sub_mul_paramErr hb₁, one_sub_mul_paramErr hb₂, mul_div_assoc,
    adaptForwardVel_div_rho hρ, adaptSteerRate]; ring

/-- Differentiable class $\mathcal{K}_\infty \cap C^1([0, \infty))$ normalization function $n$
with derivative $n'$ continuous on $[0, \infty)$ (`root.tex` line 506:
$n \in \mathcal{K}_\infty \cap C^1$). -/
structure IsC1ClassKInf (n n' : ℝ → ℝ) : Prop where
  classK : ODE.IsClassKInf n
  continuousOn_deriv : ContinuousOn n' (Ici 0)
  hasDerivWithinAt : ∀ r, 0 ≤ r → HasDerivWithinAt n (n' r) (Ici 0) r

theorem isC1ClassKInf_def (n n' : ℝ → ℝ) :
    IsC1ClassKInf n n' ↔
      ODE.IsClassKInf n ∧ ContinuousOn n' (Ici 0) ∧
        ∀ r, 0 ≤ r → HasDerivWithinAt n (n' r) (Ici 0) r :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem IsC1ClassKInf.nonneg {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ n r :=
  hn.classK.isClassK.nonneg hr

theorem IsC1ClassKInf.one_add_pos {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {r : ℝ} (hr : 0 ≤ r) : 0 < 1 + n r := by linarith [hn.nonneg hr]

theorem IsC1ClassKInf.deriv_nonneg {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ n' r := by
  have htend : Tendsto (slope n r) (𝓝[>] r) (𝓝 (n' r)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hn.hasDerivWithinAt r hr)).mono_left
      (nhdsWithin_mono r fun y hy ↦ ⟨hr.trans hy.le, hy.ne'⟩)
  refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg
    (sub_nonneg.mpr (hn.classK.isClassK.monotoneOn hr (hr.trans hy.le) hy.le))
    (sub_pos.mpr hy).le

/-- Linear normalization $n(V) = n_0 V$ ($n_0 > 0$) belongs to
$\mathcal{K}_\infty \cap C^1([0, \infty))$ (Section VI, Eq. `(24)`). -/
theorem isC1ClassKInf_linear {n₀ : ℝ} (hn₀ : 0 < n₀) :
    IsC1ClassKInf (fun r ↦ n₀ * r) (fun _ ↦ n₀) where
  classK := ODE.isClassKInf_mul_left hn₀
  continuousOn_deriv := continuousOn_const
  hasDerivWithinAt := fun r _ ↦ by
    simpa using ((hasDerivAt_id' r).const_mul n₀).hasDerivWithinAt

/-- Adaptive Control Lyapunov Function (Eq. `(24)`):
$$V_{\mathrm{a}}(\Xi, \hat{\varepsilon}_1, \hat{\varepsilon}_2) =
  \ln(1 + n(V(\Xi))) + \frac{b_1}{2\mu_1}\tilde{\varepsilon}_1^2 +
  \frac{b_2}{2\mu_2}\tilde{\varepsilon}_2^2.$$ -/
noncomputable def adaptiveCLF (n : ℝ → ℝ) (b₁ b₂ μ₁ μ₂ : ℝ)
    (Ξ : PolarState) (epsHat1 epsHat2 : ℝ) : ℝ :=
  Real.log (1 + n (globalCLF Ξ)) + (b₁ / (2 * μ₁)) * (paramErr b₁ epsHat1) ^ 2 +
    (b₂ / (2 * μ₂)) * (paramErr b₂ epsHat2) ^ 2

theorem adaptiveCLF_nonneg {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (Ξ : PolarState) (epsHat1 epsHat2 : ℝ) :
    0 ≤ adaptiveCLF n b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2 := by
  have hlog : 0 ≤ Real.log (1 + n (globalCLF Ξ)) :=
    Real.log_nonneg (by linarith [hn.nonneg (globalCLF_nonneg Ξ)])
  rw [adaptiveCLF]
  positivity

/-- Parameter update law for $\dot{\hat{\varepsilon}}_1$ (Eq. `(26)`):
$$\dot{\hat{\varepsilon}}_1 = \mu_1 \frac{n'(V(\Xi))}{1 + n(V(\Xi))}(L_{\bar{g}_1}V(\Xi))^2.$$ -/
noncomputable def adaptUpdate1 (n n' : ℝ → ℝ) (μ₁ : ℝ) (Ξ : PolarState) : ℝ :=
  μ₁ * (n' (globalCLF Ξ) / (1 + n (globalCLF Ξ))) * (lieDerivBarG1 Ξ) ^ 2

/-- Parameter update law for $\dot{\hat{\varepsilon}}_2$ (Eq. `(27)`):
$$\dot{\hat{\varepsilon}}_2 = \mu_2 \frac{n'(V(\Xi))}{1 + n(V(\Xi))}(L_{g_2}V(\Xi))^2.$$ -/
noncomputable def adaptUpdate2 (n n' : ℝ → ℝ) (μ₂ : ℝ) (Ξ : PolarState) : ℝ :=
  μ₂ * (n' (globalCLF Ξ) / (1 + n (globalCLF Ξ))) * (lieDerivG2 Ξ) ^ 2

theorem adaptUpdate1_nonneg {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) (Ξ : PolarState) : 0 ≤ adaptUpdate1 n n' μ₁ Ξ := by
  have := hn.deriv_nonneg (globalCLF_nonneg Ξ); have := hn.one_add_pos (globalCLF_nonneg Ξ)
  rw [adaptUpdate1]; positivity

theorem adaptUpdate2_nonneg {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂) (Ξ : PolarState) : 0 ≤ adaptUpdate2 n n' μ₂ Ξ := by
  have := hn.deriv_nonneg (globalCLF_nonneg Ξ); have := hn.one_add_pos (globalCLF_nonneg Ξ)
  rw [adaptUpdate2]; positivity

private theorem hasDerivWithinAt_globalCLF_comp_polar {Ξ : ℝ → PolarState} {v ω : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ} (hρ : rho (Ξ t) ≠ 0)
    (hΞ : HasDerivWithinAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) s t) :
    HasDerivWithinAt (fun u ↦ globalCLF (Ξ u))
      (lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t) s t := by
  refine ((hasFDerivAt_globalCLF (Ξ t)).comp_hasDerivWithinAt t hΞ).congr_deriv ?_
  rw [polarUnicycleRhs_eq_desingularizedRhs hρ, desingularizedRhs_def, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, lieDerivBarG1_def, lieDerivG2_def]
  ring

/-- Exact time-derivative identity Eqs. `(25)` & `(28)` along any closed-loop trajectory
solving `(20)`–`(22)` and `(26)`–`(27)` on $[0, \infty)$ away from $\rho = 0$:
$$\dot{V}_{\mathrm{a}} = -\frac{n'(V)}{1 + n(V)}\left[(L_{\bar{g}_1}V)^2 + (L_{g_2}V)^2\right].$$ -/
theorem hasDerivWithinAt_adaptiveCLF_comp {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ} {t : ℝ}
    (hρ : rho (Ξ t) ≠ 0)
    (hΞ : HasDerivWithinAt Ξ
      (adaptivePlantRhs b₁ b₂ (Ξ t) (adaptForwardVel (Ξ t) (epsHat1 t))
        (adaptSteerRate (Ξ t) (epsHat2 t))) (Ici 0) t)
    (hepsHat1 : HasDerivWithinAt epsHat1 (adaptUpdate1 n n' μ₁ (Ξ t)) (Ici 0) t)
    (hepsHat2 : HasDerivWithinAt epsHat2 (adaptUpdate2 n n' μ₂ (Ξ t)) (Ici 0) t) :
    HasDerivWithinAt (fun s ↦ adaptiveCLF n b₁ b₂ μ₁ μ₂ (Ξ s) (epsHat1 s) (epsHat2 s))
      (-(n' (globalCLF (Ξ t)) / (1 + n (globalCLF (Ξ t)))) *
        ((lieDerivBarG1 (Ξ t)) ^ 2 + (lieDerivG2 (Ξ t)) ^ 2)) (Ici 0) t := by
  have hV_raw := hasDerivWithinAt_globalCLF_comp_polar
    (v := fun s ↦ b₁ * adaptForwardVel (Ξ s) (epsHat1 s))
    (ω := fun s ↦ b₂ * adaptSteerRate (Ξ s) (epsHat2 s)) hρ hΞ
  rw [adapt_globalCLF_deriv_identity hb₁ hb₂ hρ] at hV_raw
  have hΞ_ne : Ξ t ≠ 0 := fun h ↦ by simp [h] at hρ
  have hV_pos : 0 < globalCLF (Ξ t) := globalCLF_pos_of_ne_zero hΞ_ne
  have hn_deriv : HasDerivAt n (n' (globalCLF (Ξ t))) (globalCLF (Ξ t)) :=
    (hn.hasDerivWithinAt (globalCLF (Ξ t)) hV_pos.le).hasDerivAt (Ici_mem_nhds hV_pos)
  have hlog_deriv :=
    ((hn_deriv.comp_hasDerivWithinAt t hV_raw).const_add 1).log
      (hn.one_add_pos hV_pos.le).ne'
  have herr1 := (by simpa only [pow_two, two_mul, add_mul] using
    (hasDerivWithinAt_paramErr b₁ hepsHat1).fun_mul (hasDerivWithinAt_paramErr b₁ hepsHat1) :
    HasDerivWithinAt (fun s ↦ (paramErr b₁ (epsHat1 s)) ^ 2) _ (Ici 0) t).const_mul
      (b₁ / (2 * μ₁))
  have herr2 := (by simpa only [pow_two, two_mul, add_mul] using
    (hasDerivWithinAt_paramErr b₂ hepsHat2).fun_mul (hasDerivWithinAt_paramErr b₂ hepsHat2) :
    HasDerivWithinAt (fun s ↦ (paramErr b₂ (epsHat2 s)) ^ 2) _ (Ici 0) t).const_mul
      (b₂ / (2 * μ₂))
  refine ((hlog_deriv.fun_add herr1).fun_add herr2).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [adaptUpdate1, adaptUpdate2]; field_simp [hμ₁, hμ₂]; ring

/-- Closed-loop adaptive unicycle trajectory solving Eqs. `(20)`–`(22)` and `(26)`–`(27)` on
$[0, \infty)$ (with forward right-hand derivative at $t = 0$). -/
def IsAdaptiveClosedLoop (n n' : ℝ → ℝ) (b₁ b₂ μ₁ μ₂ : ℝ)
    (Ξ : ℝ → PolarState) (epsHat1 epsHat2 : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, HasDerivWithinAt Ξ
    (adaptivePlantRhs b₁ b₂ (Ξ t) (adaptForwardVel (Ξ t) (epsHat1 t))
      (adaptSteerRate (Ξ t) (epsHat2 t))) (Ici 0) t) ∧
  (∀ t ≥ 0, HasDerivWithinAt epsHat1 (adaptUpdate1 n n' μ₁ (Ξ t)) (Ici 0) t) ∧
  (∀ t ≥ 0, HasDerivWithinAt epsHat2 (adaptUpdate2 n n' μ₂ (Ξ t)) (Ici 0) t)

/-! ### Theorem 2: Overshoot Bound, Forward Invariance & State Regulation (Eqs. `(29)`–`(33)`) -/

/-- Combined state-and-parameter-error Euclidean norm
$\Upsilon = |(\rho, \delta, \gamma, \tilde{\varepsilon}_1, \tilde{\varepsilon}_2)| =
  \sqrt{\|\Xi\|^2 + \tilde{\varepsilon}_1^2 + \tilde{\varepsilon}_2^2}$ (Eq. `(31)`). -/
noncomputable def adaptTotalNorm (Ξ : PolarState) (epsTilde1 epsTilde2 : ℝ) : ℝ :=
  Real.sqrt (‖Ξ‖ ^ 2 + epsTilde1 ^ 2 + epsTilde2 ^ 2)

theorem norm_le_adaptTotalNorm (Ξ : PolarState) (epsTilde1 epsTilde2 : ℝ) :
    ‖Ξ‖ ≤ adaptTotalNorm Ξ epsTilde1 epsTilde2 :=
  Real.sqrt_sq (norm_nonneg Ξ) ▸
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg epsTilde1, sq_nonneg epsTilde2])

theorem sqrt_err_sq_le_adaptTotalNorm (Ξ : PolarState) (epsTilde1 epsTilde2 : ℝ) :
    Real.sqrt (epsTilde1 ^ 2 + epsTilde2 ^ 2) ≤ adaptTotalNorm Ξ epsTilde1 epsTilde2 :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖Ξ‖])

theorem adaptTotalNorm_le_sqrt_two_max (Ξ : PolarState) (epsTilde1 epsTilde2 : ℝ) :
    adaptTotalNorm Ξ epsTilde1 epsTilde2 ≤
      Real.sqrt 2 * max ‖Ξ‖ (Real.sqrt (epsTilde1 ^ 2 + epsTilde2 ^ 2)) := by
  set e := Real.sqrt (epsTilde1 ^ 2 + epsTilde2 ^ 2); set m := max ‖Ξ‖ e
  have hm : 0 ≤ m := le_trans (norm_nonneg Ξ) (le_max_left _ _)
  have h1 : ‖Ξ‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg Ξ) (le_max_left ‖Ξ‖ e) 2
  have h2 : epsTilde1 ^ 2 + epsTilde2 ^ 2 ≤ m ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ‖Ξ‖ e) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  rw [adaptTotalNorm, ← Real.sqrt_sq hm, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Lower adaptation-weight constant $c_1 = \min\{b_1/(2\mu_1), b_2/(2\mu_2)\}$ (Eq. `(33)`). -/
noncomputable def adaptWeightMin (b₁ b₂ μ₁ μ₂ : ℝ) : ℝ := min (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂))

/-- Upper adaptation-weight constant $c_2 = \max\{b_1/(2\mu_1), b_2/(2\mu_2)\}$ (Eq. `(33)`). -/
noncomputable def adaptWeightMax (b₁ b₂ μ₁ μ₂ : ℝ) : ℝ := max (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂))

/-- Inverse $\alpha^{-1} : \mathbb{R} \to [0, \infty)$ of a class $\mathcal{K}_\infty$ function
$\alpha$, extended by `0` on $(-\infty, 0]$. -/
noncomputable def invClassKInfty (α : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else sSup {r : ℝ | 0 ≤ r ∧ α r ≤ s}

theorem invClassKInfty_eq_of_eq {α : ℝ → ℝ} (hα : IsClassKInfty α)
    {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : α r = s) : invClassKInfty α s = r := by
  by_cases hs0 : s ≤ 0
  · rw [invClassKInfty, ite_eq_left hs0, hα.isClassK.strictMonoOn.injOn hr le_rfl
      (hs.trans ((le_antisymm hs0 (hs ▸ hα.isClassK.nonneg hr)).trans
        hα.isClassK.map_zero.symm))]
  · rw [invClassKInfty, ite_eq_right hs0]
    have hset : {x : ℝ | 0 ≤ x ∧ α x ≤ s} = Icc 0 r := by
      ext x; simp only [mem_ofPred_eq, mem_Icc]
      refine ⟨fun hx ↦ ⟨hx.1, ?_⟩, fun hx ↦ ⟨hx.1, ?_⟩⟩
      · by_contra hlt
        linarith [hx.2, hα.isClassK.strictMonoOn hr hx.1 (not_le.mp hlt)]
      · exact hs ▸ hα.isClassK.monotoneOn hx.1 hr hx.2
    rw [hset, csSup_Icc hr]

theorem apply_invClassKInfty_eq {α : ℝ → ℝ} (hα : IsClassKInfty α)
    {s : ℝ} (hs : 0 ≤ s) : α (invClassKInfty α s) = s := by
  obtain ⟨r, hr, hrs⟩ := (isClassKInftyOn_top_iff_isClassKInf.mpr hα).surjOn_Ici hs
  rw [invClassKInfty_eq_of_eq hα ((inDomain_top r).mp hr) hrs, hrs]

theorem le_invClassKInfty_iff {α : ℝ → ℝ} (hα : IsClassKInfty α)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : r ≤ invClassKInfty α s ↔ α r ≤ s := by
  have hnonneg : 0 ≤ invClassKInfty α s := by
    obtain ⟨r₀, hr₀, hrs₀⟩ := (isClassKInftyOn_top_iff_isClassKInf.mpr hα).surjOn_Ici hs
    rw [invClassKInfty_eq_of_eq hα ((inDomain_top r₀).mp hr₀) hrs₀]
    exact (inDomain_top r₀).mp hr₀
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmono := hα.isClassK.monotoneOn hr hnonneg h
    rwa [apply_invClassKInfty_eq hα hs] at hmono
  · by_contra hlt
    have hgt : s < α r := (apply_invClassKInfty_eq hα hs) ▸
      hα.isClassK.strictMonoOn hnonneg hr (not_le.mp hlt)
    linarith

theorem isClassKInfty_comp {g f : ℝ → ℝ} (hg : IsClassKInfty g) (hf : IsClassKInfty f) :
    IsClassKInfty (g ∘ f) :=
  hg.comp hf

theorem isClassKInfty_min {f g : ℝ → ℝ} (hf : IsClassKInfty f) (hg : IsClassKInfty g) :
    IsClassKInfty (fun r ↦ min (f r) (g r)) := by
  refine ⟨⟨hf.isClassK.continuousOn.inf hg.isClassK.continuousOn,
    by simp [hf.isClassK.map_zero, hg.isClassK.map_zero],
    fun _ hx _ hy hxy ↦ min_lt_min (hf.isClassK.strictMonoOn hx hy hxy)
      (hg.isClassK.strictMonoOn hx hy hxy)⟩, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  filter_upwards [hf.tendsto_atTop.eventually_ge_atTop M,
    hg.tendsto_atTop.eventually_ge_atTop M] with r hr1 hr2
  exact le_min hr1 hr2

theorem isClassKInfty_max {f g : ℝ → ℝ} (hf : IsClassKInfty f) (hg : IsClassKInfty g) :
    IsClassKInfty (fun r ↦ max (f r) (g r)) :=
  ⟨⟨hf.isClassK.continuousOn.sup hg.isClassK.continuousOn,
    by simp [hf.isClassK.map_zero, hg.isClassK.map_zero],
    fun _ hx _ hy hxy ↦ max_lt_max (hf.isClassK.strictMonoOn hx hy hxy)
      (hg.isClassK.strictMonoOn hx hy hxy)⟩,
    tendsto_atTop_mono (fun r ↦ le_max_left _ _) hf.tendsto_atTop⟩

theorem isClassKInfty_const_mul_sq {c : ℝ} (hc : 0 < c) :
    IsClassKInfty (fun r : ℝ ↦ c * r ^ 2) :=
  (ODE.isClassKInf_pow two_ne_zero).const_mul hc

theorem invClassKInfty_const_mul_sq {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) :
    invClassKInfty (fun r : ℝ ↦ c * r ^ 2) s = Real.sqrt (s / c) := by
  refine invClassKInfty_eq_of_eq (isClassKInfty_const_mul_sq hc) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (div_nonneg hs hc.le), mul_div_cancel₀ _ hc.ne']

/-- Lower comparison function $a_1(r) = \min\{(n \circ \alpha_1)(r), r^2\}$ in Theorem 2
(Eq. `(31)`). -/
noncomputable def adaptClassKLower (n α₁ : ℝ → ℝ) (r : ℝ) : ℝ := min (n (α₁ r)) (r ^ 2)

/-- Upper comparison function $a_2(r) = \max\{(n \circ \alpha_2)(r), r^2\}$ in Theorem 2
(Eq. `(31)`). -/
noncomputable def adaptClassKUpper (n α₂ : ℝ → ℝ) (r : ℝ) : ℝ := max (n (α₂ r)) (r ^ 2)

theorem isClassKInfty_adaptClassKLower {n n' α₁ : ℝ → ℝ}
    (hn : IsC1ClassKInf n n') (hα₁ : IsClassKInfty α₁) :
    IsClassKInfty (adaptClassKLower n α₁) := by
  change IsClassKInfty (fun r ↦ min (n (α₁ r)) (r ^ 2))
  simpa using
    isClassKInfty_min (isClassKInfty_comp hn.classK hα₁) (isClassKInfty_const_mul_sq zero_lt_one)

theorem isClassKInfty_adaptClassKUpper {n n' α₂ : ℝ → ℝ}
    (hn : IsC1ClassKInf n n') (hα₂ : IsClassKInfty α₂) :
    IsClassKInfty (adaptClassKUpper n α₂) := by
  change IsClassKInfty (fun r ↦ max (n (α₂ r)) (r ^ 2))
  simpa using
    isClassKInfty_max (isClassKInfty_comp hn.classK hα₂) (isClassKInfty_const_mul_sq zero_lt_one)

private theorem monotoneOn_Ici_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) (hf' : ∀ t ≥ 0, 0 ≤ f' t) :
    MonotoneOn f (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact ((hf t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [((hf t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact hf' t ht.le

/-- Forward invariance of the open half-space $\{\rho > 0\}$ along every closed-loop adaptive
trajectory starting with $\rho(\Xi(0)) > 0$. -/
theorem adaptiveCLF_forward_invariant_rho {b₁ b₂ : ℝ}
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (adaptivePlantRhs b₁ b₂ (Ξ t) (adaptForwardVel (Ξ t) (epsHat1 t))
        (adaptSteerRate (Ξ t) (epsHat2 t))) (Ici 0) t)
    (hepsHat1_cont : ContinuousOn epsHat1 (Ici 0)) (hρ₀ : 0 < rho (Ξ 0)) :
    ∀ t ≥ 0, 0 < rho (Ξ t) := by
  have hΞ_cont : ContinuousOn Ξ (Ici 0) := fun t ht ↦ (hΞ t ht).continuousWithinAt
  let ϕ : ℝ → ℝ := fun s ↦ b₁ * epsHat1 s * lieDerivBarG1 (Ξ s) * Real.cos (gamma (Ξ s))
  let ϕ_ext : ℝ → ℝ := fun s ↦ ϕ (max s 0)
  have hϕ_ext_cont : Continuous ϕ_ext :=
    (((continuousOn_const.mul hepsHat1_cont).mul
      (continuous_lieDerivBarG1.comp_continuousOn hΞ_cont)).mul
      (Real.continuous_cos.comp_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn hΞ_cont)))
      |>.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let I : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, ϕ_ext s)
  have hint_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, ϕ_ext s) (ϕ_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hϕ_ext_cont.intervalIntegrable 0 t)
      (hϕ_ext_cont.stronglyMeasurableAtFilter volume (nhds t)) hϕ_ext_cont.continuousAt
  have hI_deriv : ∀ t ≥ 0, HasDerivWithinAt I (-ϕ t * I t) (Ici 0) t := fun t ht ↦ by
    have h := hint_deriv t; rw [show ϕ_ext t = ϕ t by simp [ϕ_ext, max_eq_left ht]] at h
    exact (by simpa [I, mul_comm] using h.neg.exp : HasDerivAt I (-ϕ t * I t) t).hasDerivWithinAt
  have hρ_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ rho (Ξ s)) (ϕ t * rho (Ξ t)) (Ici 0) t :=
    fun t ht ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt).comp_hasDerivWithinAt t
        (hΞ t ht)).congr_deriv (by
          change rho (adaptivePlantRhs b₁ b₂ (Ξ t) (adaptForwardVel (Ξ t) (epsHat1 t))
            (adaptSteerRate (Ξ t) (epsHat2 t))) = ϕ t * rho (Ξ t)
          rw [rho_adaptivePlantRhs, adaptForwardVel]; dsimp only [ϕ]; ring)
  have hprod_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ rho (Ξ s) * I s) 0 (Ici 0) t :=
    fun t ht ↦ ((hρ_deriv t ht).mul (hI_deriv t ht)).congr_deriv (by ring)
  have hprod_cont : ContinuousOn (fun s ↦ rho (Ξ s) * I s) (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hΞ_cont).mul
      (Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hint_deriv t).continuousAt).neg).continuousOn
  have hconst_Ioi : ∀ t ∈ Ioi (0 : ℝ), rho (Ξ t) * I t = rho (Ξ 1) * I 1 := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy ↦ ((hprod_deriv y hy.le).hasDerivAt
        (Ici_mem_nhds hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ((hprod_deriv y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv) ht zero_lt_one
  have h10 : rho (Ξ 1) * I 1 = rho (Ξ 0) * I 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst_Ioi x hx).symm))
    ((hprod_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  intro t ht
  have hprod_eq : rho (Ξ t) * I t = rho (Ξ 0) := by
    have hI0 : I 0 = 1 := by simp [I]
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [hI0]
    · rw [hconst_Ioi t hpos, h10, hI0, mul_one]
  have hI_pos : 0 < I t := Real.exp_pos _; nlinarith

/-- Nonincreasing property of the adaptive CLF $V_{\mathrm{a}}(t)$ on $[0, \infty)$. -/
theorem adaptiveCLF_antitoneOn {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2)
    (hρ₀ : 0 < rho (Ξ 0)) :
    AntitoneOn (fun s ↦ adaptiveCLF n b₁ b₂ μ₁ μ₂ (Ξ s) (epsHat1 s) (epsHat2 s)) (Ici 0) := by
  obtain ⟨hΞ, hepsHat1, hepsHat2⟩ := hcl
  have hρ_pos := adaptiveCLF_forward_invariant_rho hΞ
    (fun t ht ↦ (hepsHat1 t ht).continuousWithinAt) hρ₀
  have hmono := monotoneOn_Ici_of_hasDerivWithinAt_nonneg (fun t ht ↦
    (hasDerivWithinAt_adaptiveCLF_comp hn hb₁.ne' hb₂.ne' hμ₁.ne' hμ₂.ne' (hρ_pos t ht).ne'
      (hΞ t ht) (hepsHat1 t ht) (hepsHat2 t ht)).neg) fun t _ ↦ by
      have := hn.deriv_nonneg (globalCLF_nonneg (Ξ t))
      have := hn.one_add_pos (globalCLF_nonneg (Ξ t))
      have : 0 ≤ (n' (globalCLF (Ξ t)) / (1 + n (globalCLF (Ξ t)))) *
        ((lieDerivBarG1 (Ξ t)) ^ 2 + (lieDerivG2 (Ξ t)) ^ 2) := by positivity
      linarith
  intro s₁ hs₁ s₂ hs₂ h12; have := hmono hs₁ hs₂ h12; simp only [Pi.neg_apply] at this; linarith

/-- Sublevel bound Eq. `(29)`:
$$\ln(1 + n(V(\Xi(t)))) + c_1(\tilde{\varepsilon}_1(t)^2 + \tilde{\varepsilon}_2(t)^2) \le
  \ln(1 + n(V(\Xi(0)))) + c_2(\tilde{\varepsilon}_1(0)^2 + \tilde{\varepsilon}_2(0)^2).$$ -/
theorem adaptiveCLF_le_init {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2)
    (hρ₀ : 0 < rho (Ξ 0)) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + n (globalCLF (Ξ t))) +
      adaptWeightMin b₁ b₂ μ₁ μ₂ *
        ((paramErr b₁ (epsHat1 t)) ^ 2 + (paramErr b₂ (epsHat2 t)) ^ 2) ≤
    Real.log (1 + n (globalCLF (Ξ 0))) +
      adaptWeightMax b₁ b₂ μ₁ μ₂ *
        ((paramErr b₁ (epsHat1 0)) ^ 2 + (paramErr b₂ (epsHat2 0)) ^ 2) := by
  have hVa := adaptiveCLF_antitoneOn hn hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀ self_mem_Ici ht ht
  dsimp only at hVa; rw [adaptiveCLF, adaptiveCLF] at hVa; rw [adaptWeightMin, adaptWeightMax]
  have := min_le_left (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂))
  have := min_le_right (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂))
  have := le_max_left (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂))
  have := le_max_right (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂))
  nlinarith [sq_nonneg (paramErr b₁ (epsHat1 t)), sq_nonneg (paramErr b₂ (epsHat2 t)),
    sq_nonneg (paramErr b₁ (epsHat1 0)), sq_nonneg (paramErr b₂ (epsHat2 0))]

/-- **Theorem 2 (Part I — $\mathcal{K}_\infty$ overshoot bound, repaired from Eq. `(32)`)**:
for every trajectory initialized in $\{\rho > 0\} \times \mathbb{R}^2 \times \mathbb{R}^2$,
$$\Upsilon(t) \le \sqrt{2}\,a_1^{-1}\!\left(\exp\!\left(\max\left\{1, \frac{1}{c_1}\right\}
  (1 + c_2)\,a_2(\Upsilon(0))\right) - 1\right), \quad \forall t \ge 0,$$
where the prefactor $\sqrt{2}$ and exponent weight $\max\{1, 1/c_1\}(1 + c_2)$ repair the
constants $M = \max\{1, c_2/c_1\}$ and $m = \max\{c_2, 1/c_2\}$ in Eq. `(32)`. -/
theorem theorem2_overshoot_bound {n n' α₁ α₂ : ℝ → ℝ}
    (hn : IsC1ClassKInf n n') (hα₁ : IsClassKInfty α₁) (hα₂ : IsClassKInfty α₂)
    (hV_low : ∀ Ξ : PolarState, α₁ ‖Ξ‖ ≤ globalCLF Ξ)
    (hV_high : ∀ Ξ : PolarState, globalCLF Ξ ≤ α₂ ‖Ξ‖)
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2)
    (hρ₀ : 0 < rho (Ξ 0)) {t : ℝ} (ht : 0 ≤ t) :
    adaptTotalNorm (Ξ t) (paramErr b₁ (epsHat1 t)) (paramErr b₂ (epsHat2 t)) ≤
      Real.sqrt 2 * invClassKInfty (adaptClassKLower n α₁)
        (Real.exp (max 1 (1 / adaptWeightMin b₁ b₂ μ₁ μ₂) *
          (1 + adaptWeightMax b₁ b₂ μ₁ μ₂) *
          adaptClassKUpper n α₂
            (adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0)))) - 1) := by
  set c₁ := adaptWeightMin b₁ b₂ μ₁ μ₂; set c₂ := adaptWeightMax b₁ b₂ μ₁ μ₂
  set a₁ := adaptClassKLower n α₁; set a₂ := adaptClassKUpper n α₂
  set ups0 := adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0))
  set et := Real.sqrt ((paramErr b₁ (epsHat1 t)) ^ 2 + (paramErr b₂ (epsHat2 t)) ^ 2)
  set B := max 1 (1 / c₁) * (1 + c₂) * a₂ ups0
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂_pos : 0 < c₂ := lt_max_of_lt_left (by positivity)
  have ha₁ := isClassKInfty_adaptClassKLower hn hα₁
  have ha₂ := isClassKInfty_adaptClassKUpper hn hα₂
  have hsub := adaptiveCLF_le_init hn hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀ ht
  have hnV0_le : n (globalCLF (Ξ 0)) ≤ a₂ ups0 := le_trans
    (hn.classK.isClassK.monotoneOn (globalCLF_nonneg _)
      (hα₂.isClassK.nonneg (Real.sqrt_nonneg _))
      (le_trans (hV_high (Ξ 0)) (hα₂.isClassK.monotoneOn (norm_nonneg _)
        (Real.sqrt_nonneg _) (norm_le_adaptTotalNorm _ _ _))))
    (le_max_left _ _)
  have herr0_le : (paramErr b₁ (epsHat1 0)) ^ 2 + (paramErr b₂ (epsHat2 0)) ^ 2 ≤ a₂ ups0 := by
    have hsq0 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_err_sq_le_adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0))) 2
    rw [Real.sq_sqrt (by positivity)] at hsq0; exact le_trans hsq0 (le_max_right _ _)
  have ha₂_nonneg : 0 ≤ a₂ ups0 := ha₂.isClassK.nonneg (Real.sqrt_nonneg _)
  have hrhs_le : Real.log (1 + n (globalCLF (Ξ 0))) +
      c₂ * ((paramErr b₁ (epsHat1 0)) ^ 2 + (paramErr b₂ (epsHat2 0)) ^ 2) ≤
      (1 + c₂) * a₂ ups0 := by
    have := Real.log_le_sub_one_of_pos (hn.one_add_pos (globalCLF_nonneg (Ξ 0))); nlinarith
  have ha₁_norm_nonneg : 0 ≤ a₁ ‖Ξ t‖ := ha₁.isClassK.nonneg (norm_nonneg (Ξ t))
  have ha₁_norm_le : a₁ ‖Ξ t‖ ≤ n (globalCLF (Ξ t)) := le_trans (min_le_left _ _)
    (hn.classK.isClassK.monotoneOn
      (hα₁.isClassK.nonneg (norm_nonneg (Ξ t)))
      (globalCLF_nonneg (Ξ t)) (hV_low (Ξ t)))
  have hlog_low : Real.log (1 + a₁ ‖Ξ t‖) ≤ Real.log (1 + n (globalCLF (Ξ t))) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha₁_et_le : a₁ et ≤ (paramErr b₁ (epsHat1 t)) ^ 2 + (paramErr b₂ (epsHat2 t)) ^ 2 :=
    le_trans (min_le_right _ _) (by rw [Real.sq_sqrt (by positivity)])
  have hlog_nonneg : 0 ≤ Real.log (1 + a₁ ‖Ξ t‖) := Real.log_nonneg (by linarith)
  have ha₁_et_nonneg : 0 ≤ a₁ et := ha₁.isClassK.nonneg (Real.sqrt_nonneg _)
  have hprod_nonneg : 0 ≤ (1 + c₂) * a₂ ups0 := by positivity
  have hbound1 : Real.log (1 + a₁ ‖Ξ t‖) ≤ B := by
    have := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (1 / c₁)) hprod_nonneg
    dsimp only [B]; nlinarith
  have hbound2 : a₁ et ≤ B := by
    have het_div : a₁ et ≤ (1 / c₁) * ((1 + c₂) * a₂ ups0) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₁_pos]; nlinarith
    have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (1 / c₁)) hprod_nonneg
    dsimp only [B]; linarith
  have hB_nonneg : 0 ≤ B := le_trans hlog_nonneg hbound1
  have hexp_sub_nonneg : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB_nonneg]
  have ha₁_norm_exp : a₁ ‖Ξ t‖ ≤ Real.exp B - 1 := by
    have h1 := Real.exp_le_exp.mpr hbound1; rw [Real.exp_log (by linarith)] at h1; linarith
  exact le_trans (adaptTotalNorm_le_sqrt_two_max _ _ _) (mul_le_mul_of_nonneg_left
    (max_le ((le_invClassKInfty_iff ha₁ (norm_nonneg _) hexp_sub_nonneg).mpr ha₁_norm_exp)
      ((le_invClassKInfty_iff ha₁ (Real.sqrt_nonneg _) hexp_sub_nonneg).mpr
        (by linarith [Real.add_one_le_exp B]))) (Real.sqrt_nonneg _))

/-- Explicit quadratic + linear instantiation of Theorem 2 using the global strict CLF bounds
$\frac{1}{3}\|\Xi\|^2 \le V(\Xi) \le 3\|\Xi\|^2$ (`PolarUnicycle.lean`) and linear normalization
$n(V) = n_0 V$ ($n_0 > 0$). -/
theorem theorem2_overshoot_bound_quadratic_linear {n₀ b₁ b₂ μ₁ μ₂ : ℝ}
    (hn₀ : 0 < n₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop (fun r ↦ n₀ * r) (fun _ ↦ n₀) b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2)
    (hρ₀ : 0 < rho (Ξ 0)) {t : ℝ} (ht : 0 ≤ t) :
    adaptTotalNorm (Ξ t) (paramErr b₁ (epsHat1 t)) (paramErr b₂ (epsHat2 t)) ≤
      Real.sqrt 2 * Real.sqrt ((Real.exp (max 1 (1 / adaptWeightMin b₁ b₂ μ₁ μ₂) *
        (1 + adaptWeightMax b₁ b₂ μ₁ μ₂) * (max (3 * n₀) 1 *
          (adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0))) ^ 2)) - 1) /
        min (n₀ / 3) 1) := by
  have hgen := theorem2_overshoot_bound (isC1ClassKInf_linear hn₀)
    (isClassKInfty_const_mul_sq (by norm_num)) (isClassKInfty_const_mul_sq (by norm_num))
    one_third_norm_sq_le_globalCLF globalCLF_le_three_mul_norm_sq hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀ ht
  have ha₁_eq : adaptClassKLower (fun r ↦ n₀ * r) (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 2) =
      fun r : ℝ ↦ min (n₀ / 3) 1 * r ^ 2 := by
    ext r; simp only [adaptClassKLower, min_mul_of_nonneg _ _ (sq_nonneg r), one_mul]; ring_nf
  have ha₂_eq : adaptClassKUpper (fun r ↦ n₀ * r) (fun r : ℝ ↦ 3 * r ^ 2) =
      fun r : ℝ ↦ max (3 * n₀) 1 * r ^ 2 := by
    ext r; simp only [adaptClassKUpper, max_mul_of_nonneg _ _ (sq_nonneg r), one_mul]; ring_nf
  rw [ha₁_eq, ha₂_eq] at hgen
  have : 0 ≤ max 1 (1 / adaptWeightMin b₁ b₂ μ₁ μ₂) := le_trans zero_le_one (le_max_left _ _)
  have : 0 ≤ adaptWeightMax b₁ b₂ μ₁ μ₂ := le_max_of_le_left (by positivity)
  have hB : 0 ≤ max 1 (1 / adaptWeightMin b₁ b₂ μ₁ μ₂) * (1 + adaptWeightMax b₁ b₂ μ₁ μ₂) *
      (max (3 * n₀) 1 *
        (adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0))) ^ 2) := by
    positivity
  rwa [invClassKInfty_const_mul_sq (lt_min (by positivity) zero_lt_one)
    (by linarith [Real.one_le_exp hB])] at hgen

/-- Uniform trajectory bounds for the polar state $\Xi(t)$ and parameter estimates
$\hat{\varepsilon}_1(t), \hat{\varepsilon}_2(t)$ on $[0, \infty)$. -/
theorem adaptive_trajectory_bounds {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2) (hρ₀ : 0 < rho (Ξ 0)) :
    ∃ R : ℝ, (∀ t ≥ 0, ‖Ξ t‖ ≤ R) ∧
      (∀ t ≥ 0, |epsHat1 t| ≤ 1 / b₁ + R) ∧ (∀ t ≥ 0, |epsHat2 t| ≤ 1 / b₂ + R) := by
  set ups0 := adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0))
  set R := Real.sqrt 2 * invClassKInfty (adaptClassKLower n (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 2))
    (Real.exp (max 1 (1 / adaptWeightMin b₁ b₂ μ₁ μ₂) * (1 + adaptWeightMax b₁ b₂ μ₁ μ₂) *
      adaptClassKUpper n (fun r : ℝ ↦ 3 * r ^ 2) ups0) - 1)
  have htot : ∀ t ≥ 0,
      adaptTotalNorm (Ξ t) (paramErr b₁ (epsHat1 t)) (paramErr b₂ (epsHat2 t)) ≤ R := fun t ht ↦
    theorem2_overshoot_bound hn (isClassKInfty_const_mul_sq (by norm_num))
      (isClassKInfty_const_mul_sq (by norm_num))
      one_third_norm_sq_le_globalCLF globalCLF_le_three_mul_norm_sq hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀ ht
  have herr_abs : ∀ {b epsHat : ℝ}, 0 < b → |paramErr b epsHat| ≤ R → |epsHat| ≤ 1 / b + R := by
    intro b epsHat hb h1; rw [paramErr] at h1
    have htri : |epsHat| ≤ |1 / b| + |1 / b - epsHat| := by
      simpa using norm_sub_le (1 / b) (1 / b - epsHat)
    rw [abs_of_pos (one_div_pos.mpr hb)] at htri; linarith
  refine ⟨R, fun t ht ↦ le_trans (norm_le_adaptTotalNorm _ _ _) (htot t ht),
    fun t ht ↦ herr_abs hb₁ (by
      rw [← Real.sqrt_sq_eq_abs]; exact le_trans (Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg (paramErr b₂ (epsHat2 t))]))
        (le_trans (sqrt_err_sq_le_adaptTotalNorm _ _ _) (htot t ht))),
    fun t ht ↦ herr_abs hb₂ (by
      rw [← Real.sqrt_sq_eq_abs]; exact le_trans (Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg (paramErr b₁ (epsHat1 t))]))
        (le_trans (sqrt_err_sq_le_adaptTotalNorm _ _ _) (htot t ht)))⟩

/-- **Theorem 2 (Part II — Forward invariance and global state regulation)**:
for every trajectory initialized in $\{\rho > 0\} \times \mathbb{R}^2 \times \mathbb{R}^2$, under
strict positivity $n'(r) > 0$ for all $r > 0$, $\rho(\Xi(t)) > 0$ for all $t \ge 0$ and
$\Xi(t) \to 0$ as $t \to \infty$ (proved via Barbalat's lemma on the compact adaptive CLF
sublevel set). -/
theorem theorem2_state_convergence {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    (hn_pos : ∀ r, 0 < r → 0 < n' r)
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2)
    (hρ₀ : 0 < rho (Ξ 0)) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧ Tendsto Ξ atTop (𝓝 0) := by
  have hΞ := hcl.1; have hepsHat1 := hcl.2.1; have hepsHat2 := hcl.2.2
  have hΞ_cont : ContinuousOn Ξ (Ici 0) := fun t ht ↦ (hΞ t ht).continuousWithinAt
  have hρ_pos := adaptiveCLF_forward_invariant_rho hΞ
    (fun t ht ↦ (hepsHat1 t ht).continuousWithinAt) hρ₀
  refine ⟨hρ_pos, ?_⟩
  let g : PolarState → ℝ := fun x ↦
    (n' (globalCLF x) / (1 + n (globalCLF x))) * ((lieDerivBarG1 x) ^ 2 + (lieDerivG2 x) ^ 2)
  let u : ℝ → ℝ := fun t ↦ g (Ξ t)
  have hV_cont : Continuous globalCLF := continuous_globalCLF
  have hg_cont : Continuous g :=
    ((hn.continuousOn_deriv.comp_continuous hV_cont fun x ↦ globalCLF_nonneg x).div
      (continuous_const.add
        (hn.classK.isClassK.continuousOn.comp_continuous hV_cont fun x ↦ globalCLF_nonneg x))
      fun x ↦ (hn.one_add_pos (globalCLF_nonneg x)).ne').mul
      ((continuous_lieDerivBarG1.pow 2).add (continuous_lieDerivG2.pow 2))
  have hu_cont : ContinuousOn u (Ici 0) := hg_cont.comp_continuousOn hΞ_cont
  let Va : ℝ → ℝ := fun s ↦ adaptiveCLF n b₁ b₂ μ₁ μ₂ (Ξ s) (epsHat1 s) (epsHat2 s)
  have hVa_deriv : ∀ t ≥ 0, HasDerivWithinAt Va (-u t) (Ici 0) t := fun t ht ↦ by
    simpa [Va, u, g] using hasDerivWithinAt_adaptiveCLF_comp hn hb₁.ne' hb₂.ne' hμ₁.ne' hμ₂.ne'
      (hρ_pos t ht).ne' (hΞ t ht) (hepsHat1 t ht) (hepsHat2 t ht)
  have hVa_cont : ContinuousOn Va (Ici 0) := fun t ht ↦ (hVa_deriv t ht).continuousWithinAt
  have hu_int : IntegrableOn u (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Va 0) 0
      (fun k : ℕ ↦ (hu_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) k ⊆ Ici 0))
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have heq_norm : ∫ t in (0 : ℝ)..(k : ℝ), ‖u t‖ = ∫ t in (0 : ℝ)..(k : ℝ), u t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hk] at ht; have := hn.deriv_nonneg (globalCLF_nonneg (Ξ t))
        have := hn.one_add_pos (globalCLF_nonneg (Ξ t))
        exact Real.norm_of_nonneg (by dsimp only [u, g]; positivity)
    have hftc : ∫ t in (0 : ℝ)..(k : ℝ), (-u t) = Va k - Va 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (hVa_cont.mono (by rw [uIcc_of_le hk]; exact Icc_subset_Ici_self))
        (fun t ht ↦ by
          rw [min_eq_left hk, max_eq_right hk] at ht
          exact (hVa_deriv t ht.1.le).mono (Ioi_subset_Ici ht.1.le))
        ((hu_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) k ⊆ Ici 0))
          |>.intervalIntegrable_of_Icc hk).neg
    rw [intervalIntegral.integral_neg] at hftc; rw [heq_norm]
    have := adaptiveCLF_nonneg hn hb₁ hb₂ hμ₁ hμ₂ (Ξ k) (epsHat1 k) (epsHat2 k); linarith
  obtain ⟨R, hΞ_bdd, heps1_bdd, heps2_bdd⟩ :=
    adaptive_trajectory_bounds hn hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀
  let F : PolarState × ℝ × ℝ → PolarState := fun p ↦
    desingularizedRhs p.1 (-b₁ * p.2.1 * lieDerivBarG1 p.1) (-b₂ * p.2.2 * lieDerivG2 p.1)
  have hF_cont : Continuous F := by
    have hfst : Continuous (Prod.fst : PolarState × ℝ × ℝ → PolarState) := continuous_fst
    have hv : Continuous (fun p : PolarState × ℝ × ℝ ↦ desingularizedVecField1 p.1) := by
      have hρ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp hfst
      have hγ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp hfst
      have heq : (fun p : PolarState × ℝ × ℝ ↦ desingularizedVecField1 p.1) =
          fun p ↦ (-rho p.1 * Real.cos (gamma p.1)) • mkPolarState 1 0 0 +
            Real.sin (gamma p.1) • mkPolarState 0 1 0 +
            Real.sin (gamma p.1) • mkPolarState 0 0 1 := by
        ext p i; fin_cases i <;>
          simp [desingularizedVecField1_def, mkPolarState_def, rho_def, gamma_def]
      rw [heq]; exact (((hρ.neg.mul (Real.continuous_cos.comp hγ)).smul continuous_const).add
        ((Real.continuous_sin.comp hγ).smul continuous_const)).add
        ((Real.continuous_sin.comp hγ).smul continuous_const)
    exact (((continuous_const.mul continuous_snd.fst).mul
      (continuous_lieDerivBarG1.comp hfst)).smul hv).add
      (((continuous_const.mul continuous_snd.snd).mul
        (continuous_lieDerivG2.comp hfst)).smul continuous_const)
  let K := Metric.closedBall (0 : PolarState) R ×ˢ
    (Metric.closedBall (0 : ℝ) (1 / b₁ + R) ×ˢ Metric.closedBall (0 : ℝ) (1 / b₂ + R))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : PolarState) R).prod
    ((isCompact_closedBall (0 : ℝ) (1 / b₁ + R)).prod
      (isCompact_closedBall (0 : ℝ) (1 / b₂ + R)))).exists_bound_of_continuousOn
        hF_cont.continuousOn
  have hΞ_lip : ∀ t ≥ 0, ‖adaptivePlantRhs b₁ b₂ (Ξ t)
      (adaptForwardVel (Ξ t) (epsHat1 t)) (adaptSteerRate (Ξ t) (epsHat2 t))‖ ≤ max M 0 := by
    intro t ht
    rw [adaptivePlantRhs_eq_desingularizedRhs (hρ_pos t ht).ne', mul_div_assoc,
      adaptForwardVel_div_rho (hρ_pos t ht).ne', adaptSteerRate]
    have hmem : (Ξ t, epsHat1 t, epsHat2 t) ∈ K := by
      simp only [K, mem_prod, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact ⟨hΞ_bdd t ht, heps1_bdd t ht, heps2_bdd t ht⟩
    convert le_trans (hM _ hmem) (le_max_left M 0) using 2; dsimp only [F]; ring_nf
  have hΞ_uc : UniformContinuousOn Ξ (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]; intro ε hε
    refine ⟨ε / (max M 0 + 1), div_pos hε (by positivity), fun s hs t ht hst ↦ ?_⟩
    have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ hΞ x hx) hΞ_lip ht hs
    rw [dist_eq_norm] at hst ⊢; have hden : 0 < max M 0 + 1 := by positivity
    calc ‖Ξ s - Ξ t‖ ≤ max M 0 * ‖s - t‖ := hmvt
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) := by
          nlinarith [norm_nonneg (s - t), le_max_right M 0]
      _ = ε := mul_div_cancel₀ ε hden.ne'
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hu_int
      (UniformContinuousOn.comp ((isCompact_closedBall (0 : PolarState) R)
        |>.uniformContinuousOn_of_continuous hg_cont.continuousOn) hΞ_uc fun t ht ↦ by
          simp only [Metric.mem_closedBall, dist_zero_right]; exact hΞ_bdd t ht)
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  choose seq hseq_ge hseq_dist using fun k : ℕ ↦ hnot (k : ℝ)
  obtain ⟨XiStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : PolarState) R).tendsto_subseq (x := fun k ↦ Ξ (seq k)) fun k ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hΞ_bdd (seq k) (le_trans (Nat.cast_nonneg k) (hseq_ge k))
  have hstar_ne : XiStar ≠ 0 := fun h0 ↦ by
    have hlim : Tendsto (fun k ↦ dist (Ξ (seq (φ k))) 0) atTop (𝓝 (dist XiStar 0)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hφ_lim
    rw [h0, dist_self] at hlim; linarith [ge_of_tendsto' hlim fun k ↦ hseq_dist (φ k)]
  have hg_zero : g XiStar = 0 := tendsto_nhds_unique (hg_cont.continuousAt.tendsto.comp hφ_lim)
    (hu_tendsto.comp (tendsto_atTop_mono (fun k ↦ hseq_ge (φ k))
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
  dsimp only [g] at hg_zero
  have hfrac_ne : n' (globalCLF XiStar) / (1 + n (globalCLF XiStar)) ≠ 0 :=
    (div_pos (hn_pos _ (globalCLF_pos_of_ne_zero hstar_ne))
      (hn.one_add_pos (globalCLF_nonneg XiStar))).ne'
  exact hstar_ne ((lieDeriv_eq_zero_iff XiStar).mp
    ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (lieDerivG2 XiStar),
       (mul_eq_zero.mp hg_zero).resolve_left hfrac_ne]),
     sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (lieDerivBarG1 XiStar),
       (mul_eq_zero.mp hg_zero).resolve_left hfrac_ne])⟩)

/-- **Wrong-sign initial gain robustness (Section VI, p. 7)**:
even when initialized with gains of the wrong sign ($\hat{\varepsilon}_1(0) < 0$ and
$\hat{\varepsilon}_2(0) < 0$, opposite in sign to the true inverse gains $1/b_1, 1/b_2 > 0$),
under strict positivity $n'(r) > 0$ for all $r > 0$, the parameter estimates
$\hat{\varepsilon}_1(t), \hat{\varepsilon}_2(t)$ increase monotonically and remain uniformly bounded
on $[0, \infty)$, $\rho(\Xi(t)) > 0$ is preserved for all $t \ge 0$, and $\Xi(t) \to 0$ as
$t \to \infty$. -/
theorem theorem2_wrong_sign_initial_gain {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    (hn_pos : ∀ r, 0 < r → 0 < n' r)
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hcl : IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2)
    (hρ₀ : 0 < rho (Ξ 0)) (hepsHat1₀ : epsHat1 0 < 0) (hepsHat2₀ : epsHat2 0 < 0) :
    MonotoneOn epsHat1 (Ici 0) ∧ MonotoneOn epsHat2 (Ici 0) ∧
      epsHat1 0 < 1 / b₁ ∧ epsHat2 0 < 1 / b₂ ∧
      (∃ B : ℝ, ∀ t ≥ 0, epsHat1 0 ≤ epsHat1 t ∧ epsHat1 t ≤ B ∧
        epsHat2 0 ≤ epsHat2 t ∧ epsHat2 t ≤ B) ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧ Tendsto Ξ atTop (𝓝 0) := by
  have hmono1 := monotoneOn_Ici_of_hasDerivWithinAt_nonneg hcl.2.1
    fun t _ ↦ adaptUpdate1_nonneg hn hμ₁.le (Ξ t)
  have hmono2 := monotoneOn_Ici_of_hasDerivWithinAt_nonneg hcl.2.2
    fun t _ ↦ adaptUpdate2_nonneg hn hμ₂.le (Ξ t)
  obtain ⟨R, _, heps1_bdd, heps2_bdd⟩ := adaptive_trajectory_bounds hn hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀
  obtain ⟨hρ_pos, hconv⟩ := theorem2_state_convergence hn hn_pos hb₁ hb₂ hμ₁ hμ₂ hcl hρ₀
  exact ⟨hmono1, hmono2, lt_trans hepsHat1₀ (one_div_pos.mpr hb₁),
    lt_trans hepsHat2₀ (one_div_pos.mpr hb₂),
    ⟨max (1 / b₁ + R) (1 / b₂ + R), fun t ht ↦
      ⟨hmono1 self_mem_Ici ht ht, le_trans (le_of_abs_le (heps1_bdd t ht)) (le_max_left _ _),
       hmono2 self_mem_Ici ht ht, le_trans (le_of_abs_le (heps2_bdd t ht)) (le_max_right _ _)⟩⟩,
    hρ_pos, hconv⟩

end Papers.arxiv_2509_25563

end

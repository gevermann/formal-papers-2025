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

public import Papers.arxiv_2509_25563.InverseOptimalStability
public import Papers.arxiv_2509_25563.CostPenalties
import Mathlib.Analysis.Calculus.Monotone

/-!
# Specific Inverse Optimal Designs and Infinite Gain Margin (Sections III-A, IV, and V)

This module formalizes Section III-A (Eqs. `(4)`–`(5)`), Section IV (Examples 1–4,
`\label{example:IOC1}`–`\label{example:IOC4}`), and Section V (Infinite Gain Margin `(0, ∞)` &
Actuator Saturation) of Kim, Todorovski, and Krstić (*Inverse Optimal Feedback and Gain Margins
for Unicycle Stabilization*, `arXiv:2509.25563v1`) under standard Lean axioms:

- **Section III-A & Example 1 (Quadratic penalty `quadEta`)**: specialization to
  $v^* = -\rho \varepsilon_1^2 L_{\bar{g}_1}V$ and $\omega^* = -\varepsilon_2^2 L_{g_2}V$
  (Eq. `(5)`), exact correspondence with the quadratic running cost in Eq. `(4)`,
  infinite-horizon optimality `basic_quadratic_inverse_optimality`, attainment
  `basic_quadratic_inverse_optimality_attainment`, global asymptotic stability
  `basic_quadratic_gas`, and global trajectory existence `basic_quadratic_exists_global_solution`.
- **Example 2 (Hyperbolic cosine penalty `coshEta`)**: specialization to
  $v^* = -\rho \varepsilon_1 \mathrm{arsinh}(\varepsilon_1 L_{\bar{g}_1}V)$ and
  $\omega^* = -\varepsilon_2 \mathrm{arsinh}(\varepsilon_2 L_{g_2}V)$ (Eq. `(15)`), and
  sublinear effort bounds $|v^*_{\cosh}| \le |v^*_{\mathrm{quad}}|$ and
  $|\omega^*_{\cosh}| \le |\omega^*_{\mathrm{quad}}|$.
- **Example 3 (Logarithmic-cosine bounded penalty `logCosEta`)**: specialization to
  $v^* = -\rho \varepsilon_1 \arctan(\varepsilon_1 L_{\bar{g}_1}V)$ and
  $\omega^* = -\varepsilon_2 \arctan(\varepsilon_2 L_{g_2}V)$ (Eq. `(17)`), and strict uniform
  actuator saturation $|v^*| < \overline{v}$ and $|\omega^*| < \overline{\omega}$ with
  $\varepsilon_1(\rho) = \frac{\overline{v}}{\sigma + \rho}\frac{2}{\pi}$ (Eq. `(18)`) and
  $\varepsilon_2 = \frac{2\overline{\omega}}{\pi}$ on $\{\rho \ge 0\}$.
- **Example 4 (Relay-approximating bounded penalty `relayEta`)**: specialization to Eq. `(20)`
  (continuously extended by `0` at $L_{\bar{g}_1}V = 0$ and $L_{g_2}V = 0$) and strict uniform
  actuator saturation $|v^*| < \overline{v}$ and $|\omega^*| < \overline{\omega}$ with
  $\varepsilon_1(\rho) = \frac{\overline{v}}{\sigma + \rho}$ (Eq. `(21)`) and
  $\varepsilon_2 = \overline{\omega}$ on $\{\rho \ge 0\}$.
- **Section V (Infinite gain margin `(0, ∞)` & actuator saturation)**: global asymptotic
  stability and global trajectory existence under arbitrary positive input multipliers `b₁, b₂ > 0`
  (`perturbedPlantRhs`), quadratic gain scaling `quad_gain_scaling_inverse_optimal`, descent sign
  alignment `ioc_sign_alignment`, and arbitrarily low actuator saturation
  (`arbitrarily_low_saturation_existence`, `arbitrarily_low_saturation_exists_global_solution`).
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open Set Filter Topology

private theorem abs_mul_sign_ex (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
  · simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring

private theorem mul_sign_self_ex (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private theorem abs_sign_le_one_ex (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-! ### Section III-A & Example 1: Quadratic Penalty $\eta(r) = r^2 / 2$ -/

/-- **Example 1 (`quadEta`)**: desingularized optimal forward velocity
$u_1^* = -\varepsilon_1^2 L_{\bar{g}_1}V$. -/
theorem iocOptScaledVel_quad {ε₁ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptScaledVel ⊤ quadEta' ε₁ Ξ = -(ε₁ Ξ) ^ 2 * lieDerivBarG1 Ξ := by
  rw [iocOptScaledVel_def, derivInv_quad (mul_nonneg (hε₁ Ξ hρ) (abs_nonneg _))]
  calc -ε₁ Ξ * (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ)
      = -(ε₁ Ξ) ^ 2 * (|lieDerivBarG1 Ξ| * Real.sign (lieDerivBarG1 Ξ)) := by ring
    _ = -(ε₁ Ξ) ^ 2 * lieDerivBarG1 Ξ := by rw [abs_mul_sign_ex]

/-- **Example 1 (`quadEta`, Eq. `(5a)`)**: optimal forward velocity
$v^* = -\rho \varepsilon_1^2 L_{\bar{g}_1}V$. -/
theorem iocOptForwardVel_quad {ε₁ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptForwardVel ⊤ quadEta' ε₁ Ξ = -rho Ξ * (ε₁ Ξ) ^ 2 * lieDerivBarG1 Ξ := by
  rw [iocOptForwardVel_def, iocOptScaledVel_quad hε₁ hρ]; ring

/-- **Example 1 (`quadEta`, Eq. `(5b)`)**: optimal steering rate
$\omega^* = -\varepsilon_2^2 L_{g_2}V$. -/
theorem iocOptSteerRate_quad {ε₂ : PolarState → ℝ} (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptSteerRate ⊤ quadEta' ε₂ Ξ = -(ε₂ Ξ) ^ 2 * lieDerivG2 Ξ := by
  rw [iocOptSteerRate_def, derivInv_quad (mul_nonneg (hε₂ Ξ hρ) (abs_nonneg _))]
  calc -ε₂ Ξ * (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ)
      = -(ε₂ Ξ) ^ 2 * (|lieDerivG2 Ξ| * Real.sign (lieDerivG2 Ξ)) := by ring
    _ = -(ε₂ Ξ) ^ 2 * lieDerivG2 Ξ := by rw [abs_mul_sign_ex]

/-- **Example 1 (`quadEta`)**: correspondence with the quadratic running cost in Eq. `(4)`. -/
theorem iocPolarRunningCost_quad {ε₁ ε₂ : PolarState → ℝ}
    (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x) (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) (v ω : ℝ) :
    iocPolarRunningCost ⊤ ⊤ quadEta quadEta' quadEta quadEta' ε₁ ε₂ Ξ v ω =
      (1 / 2 : ℝ) *
        ((ε₁ Ξ * lieDerivBarG1 Ξ) ^ 2 + (ε₂ Ξ * lieDerivG2 Ξ) ^ 2 +
          (v / (ε₁ Ξ * rho Ξ)) ^ 2 + (ω / ε₂ Ξ) ^ 2) := by
  rw [iocPolarRunningCost_def, iocStateCost_def,
    legendreTransform_quad (mul_nonneg (hε₁ Ξ hρ) (abs_nonneg _)),
    legendreTransform_quad (mul_nonneg (hε₂ Ξ hρ) (abs_nonneg _))]
  change (ε₁ Ξ * |lieDerivBarG1 Ξ|) ^ 2 / 2 + (ε₂ Ξ * |lieDerivG2 Ξ|) ^ 2 / 2 +
      (|v| / (ε₁ Ξ * rho Ξ)) ^ 2 / 2 + (|ω| / ε₂ Ξ) ^ 2 / 2 = _
  simp only [mul_pow, div_pow, sq_abs]
  ring

/-- **Section III-A (`basic_quadratic_inverse_optimality`, Eqs. `(4)`–`(5)`)**: for any constants
$\varepsilon_1, \varepsilon_2 > 0$, every stabilizing trajectory on $\{\rho > 0\} \times
\mathbb{R}^2$
satisfies the quadratic cost lower bound
$2 V(\Xi(0)) \le \int_0^\infty [(\varepsilon_1 L_{\bar{g}_1}V)^2 + (\varepsilon_2 L_{g_2}V)^2 +
(v/(\varepsilon_1\rho))^2 + (\omega/\varepsilon_2)^2]\,dt$. -/
theorem basic_quadratic_inverse_optimality {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {Ξ : ℝ → PolarState} {v ω : ℝ → ℝ} {J : ℝ}
    (hρ : ∀ t ≥ 0, 0 < rho (Ξ t))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) (Ici 0) t)
    (hintL : ∀ T ≥ 0, IntervalIntegrable
      (fun t ↦ (ε₁ * lieDerivBarG1 (Ξ t)) ^ 2 + (ε₂ * lieDerivG2 (Ξ t)) ^ 2 +
        (v t / (ε₁ * rho (Ξ t))) ^ 2 + (ω t / ε₂) ^ 2) MeasureTheory.volume 0 T)
    (hintV : ∀ T ≥ 0, IntervalIntegrable
      (fun t ↦ lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t)
      MeasureTheory.volume 0 T)
    (hconv : Tendsto Ξ atTop (𝓝 0))
    (hJ : Tendsto
      (fun T ↦ ∫ t in (0 : ℝ)..T,
        ((ε₁ * lieDerivBarG1 (Ξ t)) ^ 2 + (ε₂ * lieDerivG2 (Ξ t)) ^ 2 +
          (v t / (ε₁ * rho (Ξ t))) ^ 2 + (ω t / ε₂) ^ 2))
      atTop (𝓝 J)) :
    2 * globalCLF (Ξ 0) ≤ J := by
  have hopt := theorem1_infinite_horizon_optimality admissibleCostPenalty_quad
    admissibleCostPenalty_quad (fun _ _ ↦ hε₁) (fun _ _ ↦ hε₂) hρ hΞ
    (fun t ht ↦ (inDomain_top _).mpr
      (div_nonneg (abs_nonneg _) (mul_nonneg hε₁.le (hρ t ht).le)))
    (fun _ _ ↦ (inDomain_top _).mpr (div_nonneg (abs_nonneg _) hε₂.le))
    (fun T hT ↦ by
      refine ((hintL T hT).const_mul (1 / 2 : ℝ)).congr ?_
      intro t ht
      rw [uIoc_of_le hT] at ht
      exact (iocPolarRunningCost_quad (fun _ _ ↦ hε₁.le) (fun _ _ ↦ hε₂.le)
        (hρ t ht.1.le).le (v t) (ω t)).symm)
    hintV hconv
    (by
      have hJ2 : Tendsto
          (fun T ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
            ((ε₁ * lieDerivBarG1 (Ξ t)) ^ 2 + (ε₂ * lieDerivG2 (Ξ t)) ^ 2 +
              (v t / (ε₁ * rho (Ξ t))) ^ 2 + (ω t / ε₂) ^ 2))
          atTop (𝓝 ((1 / 2 : ℝ) * J)) := tendsto_const_nhds.mul hJ
      refine hJ2.congr' (Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht
      exact (iocPolarRunningCost_quad (fun _ _ ↦ hε₁.le) (fun _ _ ↦ hε₂.le)
        (hρ t ht.1).le (v t) (ω t)).symm)
  linarith

/-- **Section III-A (Global Asymptotic Stability of Eq. `(5)`)**: for any constants
$\varepsilon_1, \varepsilon_2 > 0$, the quadratic inverse optimal feedback $(v^*, \omega^*)$
globally asymptotically stabilizes the origin on $\{\rho > 0\} \times \mathbb{R}^2$. -/
theorem basic_quadratic_gas {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t)
        (iocOptForwardVel ⊤ quadEta' (fun _ ↦ ε₁) (Ξ t))
        (iocOptSteerRate ⊤ quadEta' (fun _ ↦ ε₂) (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) :=
  theorem1_opt_gas admissibleCostPenalty_quad admissibleCostPenalty_quad
    (fun _ _ ↦ hε₁) (fun _ _ ↦ hε₂) continuousOn_const continuousOn_const hρ0 hΞ

/-- **Section III-A (Cost attainment for Eq. `(5)`)**: along any closed-loop trajectory driven by
the quadratic inverse optimal feedback `(v^*, ω^*)` initialized in
$\{\rho > 0\} \times \mathbb{R}^2$,
the quadratic infinite-horizon cost attains the exact optimal value $2 V(\Xi(0))$. -/
theorem basic_quadratic_inverse_optimality_attainment {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t)
        (iocOptForwardVel ⊤ quadEta' (fun _ ↦ ε₁) (Ξ t))
        (iocOptSteerRate ⊤ quadEta' (fun _ ↦ ε₂) (Ξ t))) (Ici 0) t) :
    Tendsto
      (fun T ↦ ∫ t in (0 : ℝ)..T,
        ((ε₁ * lieDerivBarG1 (Ξ t)) ^ 2 + (ε₂ * lieDerivG2 (Ξ t)) ^ 2 +
          (iocOptForwardVel ⊤ quadEta' (fun _ ↦ ε₁) (Ξ t) / (ε₁ * rho (Ξ t))) ^ 2 +
          (iocOptSteerRate ⊤ quadEta' (fun _ ↦ ε₂) (Ξ t) / ε₂) ^ 2))
      atTop (𝓝 (2 * globalCLF (Ξ 0))) := by
  have hρ : ∀ t ≥ 0, 0 < rho (Ξ t) := (basic_quadratic_gas hε₁ hε₂ hρ0 hΞ).1
  have hcost := theorem1_opt_infinite_horizon_cost admissibleCostPenalty_quad
    admissibleCostPenalty_quad (fun _ _ ↦ hε₁) (fun _ _ ↦ hε₂)
    continuousOn_const continuousOn_const hρ0 hΞ
  refine (tendsto_const_nhds.mul hcost (a := (2 : ℝ))).congr'
    (Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  rw [iocPolarRunningCost_quad (fun _ _ ↦ hε₁.le) (fun _ _ ↦ hε₂.le) (hρ t ht.1).le]
  ring

/-- **Section III-A (Global trajectory existence, GAS, and cost attainment for Eq. `(5)`)**:
for any constants $\varepsilon_1, \varepsilon_2 > 0$ and any initial state $\Xi_0$ with
$\rho(\Xi_0) > 0$, there exists a global forward closed-loop solution in $\{\rho > 0\}$ satisfying
$V(\Xi(t)) \le V(\Xi_0)$, $\Xi(t) \to 0$, and attaining cost $2 V(\Xi_0)$. -/
theorem basic_quadratic_exists_global_solution {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {Ξ₀ : PolarState} (hρ0 : 0 < rho Ξ₀) :
    ∃ Ξ : ℝ → PolarState,
      Ξ 0 = Ξ₀ ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      ODE.IsGlobalForwardODESol
        (fun x ↦ polarUnicycleRhs x
          (iocOptForwardVel ⊤ quadEta' (fun _ ↦ ε₁) x)
          (iocOptSteerRate ⊤ quadEta' (fun _ ↦ ε₂) x))
        {x | 0 < rho x} Ξ₀ Ξ ∧
      (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
      Tendsto Ξ atTop (𝓝 0) ∧
      Tendsto
        (fun T ↦ ∫ t in (0 : ℝ)..T,
          ((ε₁ * lieDerivBarG1 (Ξ t)) ^ 2 + (ε₂ * lieDerivG2 (Ξ t)) ^ 2 +
            (iocOptForwardVel ⊤ quadEta' (fun _ ↦ ε₁) (Ξ t) / (ε₁ * rho (Ξ t))) ^ 2 +
            (iocOptSteerRate ⊤ quadEta' (fun _ ↦ ε₂) (Ξ t) / ε₂) ^ 2))
        atTop (𝓝 (2 * globalCLF Ξ₀)) := by
  obtain ⟨Ξ, hΞ0, hρ, hsol, hV, hconv⟩ :=
    theorem1_opt_exists_global_solution admissibleCostPenalty_quad admissibleCostPenalty_quad
      (fun _ _ ↦ hε₁) (fun _ _ ↦ hε₂) continuousOn_const continuousOn_const hρ0
  have hcost := basic_quadratic_inverse_optimality_attainment hε₁ hε₂ (hΞ0 ▸ hρ0)
    fun t ht ↦ hsol.hasDerivWithinAt ht
  exact ⟨Ξ, hΞ0, hρ, hsol, hV, hconv, hΞ0 ▸ hcost⟩

/-! ### Example 2: Hyperbolic Cosine Penalty $\eta(r) = \cosh(r) - 1$ -/

private theorem arsinh_mul_abs_mul_sign (ε x : ℝ) :
    Real.arsinh (ε * |x|) * Real.sign x = Real.arsinh (ε * x) := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hneg : Real.arsinh (-(ε * x)) = -Real.arsinh (ε * x) :=
      Real.sinh_injective (by simp [Real.sinh_neg])
    rw [abs_of_neg hlt, Real.sign_of_neg hlt, mul_neg ε x, hneg]; ring
  · simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt, mul_one]

/-- **Example 2 (`coshEta`, Eq. `(15a)`)**: optimal forward velocity
$v^* = -\rho \varepsilon_1 \mathrm{arsinh}(\varepsilon_1 L_{\bar{g}_1}V)$. -/
theorem iocOptForwardVel_cosh {ε₁ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptForwardVel ⊤ coshEta' ε₁ Ξ =
      -rho Ξ * ε₁ Ξ * Real.arsinh (ε₁ Ξ * lieDerivBarG1 Ξ) := by
  rw [iocOptForwardVel_eq, derivInv_cosh (mul_nonneg (hε₁ Ξ hρ) (abs_nonneg _)), mul_assoc,
    arsinh_mul_abs_mul_sign]

/-- **Example 2 (`coshEta`, Eq. `(15b)`)**: optimal steering rate
$\omega^* = -\varepsilon_2 \mathrm{arsinh}(\varepsilon_2 L_{g_2}V)$. -/
theorem iocOptSteerRate_cosh {ε₂ : PolarState → ℝ} (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptSteerRate ⊤ coshEta' ε₂ Ξ =
      -ε₂ Ξ * Real.arsinh (ε₂ Ξ * lieDerivG2 Ξ) := by
  rw [iocOptSteerRate_def, derivInv_cosh (mul_nonneg (hε₂ Ξ hρ) (abs_nonneg _)), mul_assoc,
    arsinh_mul_abs_mul_sign]

private theorem abs_arsinh_le_abs (y : ℝ) : |Real.arsinh y| ≤ |y| := by
  have hd : ∀ z : ℝ, HasDerivAt (fun x ↦ Real.sinh x - x) (Real.cosh z - 1) z :=
    fun z ↦ (Real.hasDerivAt_sinh z).sub (hasDerivAt_id' z)
  have hsinh_mono : MonotoneOn (fun z : ℝ ↦ Real.sinh z - z) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ by rw [(hd z).deriv]; linarith [Real.one_le_cosh z])
  have hle : |y| ≤ Real.sinh |y| := by
    have hm := hsinh_mono self_mem_Ici (abs_nonneg y) (abs_nonneg y)
    dsimp only at hm
    simp only [Real.sinh_zero, sub_zero, sub_nonneg] at hm
    exact hm
  rw [← Real.sinh_le_sinh]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hy), Real.sinh_arsinh]
    rw [abs_of_nonneg hy] at hle ⊢
    exact hle
  · have hnonpos : Real.arsinh y ≤ 0 := by
      rcases eq_or_lt_of_le hy with rfl | hlt
      · simp
      · exact (Real.arsinh_neg_iff.mpr hlt).le
    rw [abs_of_nonpos hnonpos, Real.sinh_neg, Real.sinh_arsinh]
    rw [abs_of_nonpos hy] at hle ⊢
    exact hle

/-- **Example 2 (Sublinear effort bound)**: $|v^*_{\cosh}| \le |v^*_{\mathrm{quad}}|$. -/
theorem abs_iocOptForwardVel_cosh_le_quad {ε₁ : PolarState → ℝ}
    (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    |iocOptForwardVel ⊤ coshEta' ε₁ Ξ| ≤ |iocOptForwardVel ⊤ quadEta' ε₁ Ξ| := by
  rw [iocOptForwardVel_cosh hε₁ hρ, iocOptForwardVel_quad hε₁ hρ]
  have h1 : |-rho Ξ * ε₁ Ξ * Real.arsinh (ε₁ Ξ * lieDerivBarG1 Ξ)| =
      |rho Ξ| * ε₁ Ξ * |Real.arsinh (ε₁ Ξ * lieDerivBarG1 Ξ)| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hε₁ Ξ hρ)]
  have h2 : |-rho Ξ * (ε₁ Ξ) ^ 2 * lieDerivBarG1 Ξ| =
      |rho Ξ| * ε₁ Ξ * |ε₁ Ξ * lieDerivBarG1 Ξ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_sq, abs_of_nonneg (hε₁ Ξ hρ)]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (abs_arsinh_le_abs _)
    (mul_nonneg (abs_nonneg _) (hε₁ Ξ hρ))

/-- **Example 2 (Sublinear effort bound)**: $|\omega^*_{\cosh}| \le |\omega^*_{\mathrm{quad}}|$. -/
theorem abs_iocOptSteerRate_cosh_le_quad {ε₂ : PolarState → ℝ}
    (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    |iocOptSteerRate ⊤ coshEta' ε₂ Ξ| ≤ |iocOptSteerRate ⊤ quadEta' ε₂ Ξ| := by
  rw [iocOptSteerRate_cosh hε₂ hρ, iocOptSteerRate_quad hε₂ hρ]
  have h1 : |-ε₂ Ξ * Real.arsinh (ε₂ Ξ * lieDerivG2 Ξ)| =
      ε₂ Ξ * |Real.arsinh (ε₂ Ξ * lieDerivG2 Ξ)| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (hε₂ Ξ hρ)]
  have h2 : |-(ε₂ Ξ) ^ 2 * lieDerivG2 Ξ| = ε₂ Ξ * |ε₂ Ξ * lieDerivG2 Ξ| := by
    rw [abs_mul, abs_mul, abs_neg, abs_sq, abs_of_nonneg (hε₂ Ξ hρ)]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (abs_arsinh_le_abs _) (hε₂ Ξ hρ)

/-! ### Example 3: Logarithmic-Cosine Bounded Penalty $\eta(r) = -\ln(\cos(r))$ -/

/-- Upper domain bound $a = \pi / 2$ for the logarithmic-cosine penalty (Example 3). -/
noncomputable def aLogCos : EReal := ((Real.pi / 2 : ℝ) : EReal)

private theorem arctan_mul_abs_mul_sign (ε x : ℝ) :
    Real.arctan (ε * |x|) * Real.sign x = Real.arctan (ε * x) := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt, mul_neg ε x, Real.arctan_neg]; ring
  · simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt, mul_one]

/-- **Example 3 (`logCosEta`, Eq. `(17a)`)**: optimal forward velocity
$v^* = -\rho \varepsilon_1 \arctan(\varepsilon_1 L_{\bar{g}_1}V)$. -/
theorem iocOptForwardVel_logCos {ε₁ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptForwardVel aLogCos logCosEta' ε₁ Ξ =
      -rho Ξ * ε₁ Ξ * Real.arctan (ε₁ Ξ * lieDerivBarG1 Ξ) := by
  rw [iocOptForwardVel_eq, aLogCos, derivInv_logCos (mul_nonneg (hε₁ Ξ hρ) (abs_nonneg _)),
    mul_assoc, arctan_mul_abs_mul_sign]

/-- **Example 3 (`logCosEta`, Eq. `(17b)`)**: optimal steering rate
$\omega^* = -\varepsilon_2 \arctan(\varepsilon_2 L_{g_2}V)$. -/
theorem iocOptSteerRate_logCos {ε₂ : PolarState → ℝ} (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptSteerRate aLogCos logCosEta' ε₂ Ξ =
      -ε₂ Ξ * Real.arctan (ε₂ Ξ * lieDerivG2 Ξ) := by
  rw [iocOptSteerRate_def, aLogCos, derivInv_logCos (mul_nonneg (hε₂ Ξ hρ) (abs_nonneg _)),
    mul_assoc, arctan_mul_abs_mul_sign]

/-- **Example 3 (Actuator saturation bound for $v^*$, Eq. `(18)`)**: with
$\varepsilon_1(\Xi) = \frac{\overline{v}}{\sigma + \rho(\Xi)} \frac{2}{\pi}$,
$|v^*(\Xi)| < \overline{v}$ for all $\rho(\Xi) \ge 0$. -/
theorem abs_iocOptForwardVel_logCos_lt {vBar σ : ℝ} (hv : 0 < vBar) (hσ : 0 < σ)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    |iocOptForwardVel aLogCos logCosEta'
      (fun x ↦ (vBar / (σ + rho x)) * (2 / Real.pi)) Ξ| < vBar := by
  have hε_nonneg : ∀ x, 0 ≤ rho x → 0 ≤ (vBar / (σ + rho x)) * (2 / Real.pi) := fun x hx ↦ by
    have : 0 < σ + rho x := by linarith
    positivity
  have hε_pos : 0 < (vBar / (σ + rho Ξ)) * (2 / Real.pi) := by
    have : 0 < σ + rho Ξ := by linarith
    positivity
  rw [iocOptForwardVel_logCos hε_nonneg hρ,
    abs_mul, abs_mul, abs_neg, abs_of_nonneg hρ, abs_of_pos hε_pos]
  rcases eq_or_lt_of_le hρ with hρ0 | hρ_pos
  · rw [← hρ0]; simpa using hv
  · have hatan : |Real.arctan (((vBar / (σ + rho Ξ)) * (2 / Real.pi)) * lieDerivBarG1 Ξ)| <
        Real.pi / 2 := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hratio : rho Ξ / (σ + rho Ξ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc rho Ξ * ((vBar / (σ + rho Ξ)) * (2 / Real.pi)) *
            |Real.arctan (((vBar / (σ + rho Ξ)) * (2 / Real.pi)) * lieDerivBarG1 Ξ)|
        < rho Ξ * ((vBar / (σ + rho Ξ)) * (2 / Real.pi)) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left hatan (mul_pos hρ_pos hε_pos)
      _ = vBar * (rho Ξ / (σ + rho Ξ)) := by
            field_simp [Real.pi_pos.ne', (show σ + rho Ξ ≠ 0 by linarith)]
      _ ≤ vBar * 1 := mul_le_mul_of_nonneg_left hratio hv.le
      _ = vBar := mul_one vBar

/-- **Example 3 (Actuator saturation bound for $\omega^*$)**: with
$\varepsilon_2 = 2\overline{\omega}/\pi$, $|\omega^*(\Xi)| < \overline{\omega}$ everywhere. -/
theorem abs_iocOptSteerRate_logCos_lt {ωBar : ℝ} (hω : 0 < ωBar) (Ξ : PolarState) :
    |iocOptSteerRate aLogCos logCosEta' (fun _ ↦ 2 * ωBar / Real.pi) Ξ| < ωBar := by
  have hε_pos : 0 < 2 * ωBar / Real.pi := by positivity
  rw [iocOptSteerRate_def, aLogCos, derivInv_logCos (mul_nonneg hε_pos.le (abs_nonneg _)),
    mul_assoc, arctan_mul_abs_mul_sign, abs_mul, abs_neg, abs_of_pos hε_pos]
  have hatan : |Real.arctan ((2 * ωBar / Real.pi) * lieDerivG2 Ξ)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  calc (2 * ωBar / Real.pi) * |Real.arctan ((2 * ωBar / Real.pi) * lieDerivG2 Ξ)|
      < (2 * ωBar / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left hatan hε_pos
    _ = ωBar := by field_simp [Real.pi_pos.ne']

/-! ### Example 4: Relay-Approximating Bounded Penalty on `[0, 1)` -/

/-- **Example 4 (`relayEta`, Eq. `(20a)`)**: optimal forward velocity. -/
theorem iocOptForwardVel_relay {ε₁ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptForwardVel 1 relayEtaDeriv ε₁ Ξ =
      if lieDerivBarG1 Ξ = 0 then 0
      else -rho Ξ * ε₁ Ξ * Real.sign (lieDerivBarG1 Ξ) /
        (1 + Real.log (1 + 1 / (ε₁ Ξ * |lieDerivBarG1 Ξ|))) := by
  by_cases hg : lieDerivBarG1 Ξ = 0
  · simp [iocOptForwardVel_eq, hg]
  · rw [ite_eq_right hg, iocOptForwardVel_eq, derivInv_relay,
      ite_eq_right (not_le.mpr (mul_pos (hε₁ Ξ hρ) (abs_pos.mpr hg)))]
    ring

/-- **Example 4 (`relayEta`, Eq. `(20b)`)**: optimal steering rate. -/
theorem iocOptSteerRate_relay {ε₂ : PolarState → ℝ} (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    iocOptSteerRate 1 relayEtaDeriv ε₂ Ξ =
      if lieDerivG2 Ξ = 0 then 0
      else -ε₂ Ξ * Real.sign (lieDerivG2 Ξ) /
        (1 + Real.log (1 + 1 / (ε₂ Ξ * |lieDerivG2 Ξ|))) := by
  by_cases hg : lieDerivG2 Ξ = 0
  · simp [iocOptSteerRate_def, hg]
  · rw [ite_eq_right hg, iocOptSteerRate_def, derivInv_relay,
      ite_eq_right (not_le.mpr (mul_pos (hε₂ Ξ hρ) (abs_pos.mpr hg)))]
    ring

/-- **Example 4 (Actuator saturation bound for $v^*$, Eq. `(21)`)**: with
$\varepsilon_1(\Xi) = \overline{v} / (\sigma + \rho(\Xi))$,
$|v^*(\Xi)| < \overline{v}$ for all $\rho(\Xi) \ge 0$. -/
theorem abs_iocOptForwardVel_relay_lt {vBar σ : ℝ} (hv : 0 < vBar) (hσ : 0 < σ)
    {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    |iocOptForwardVel 1 relayEtaDeriv (fun x ↦ vBar / (σ + rho x)) Ξ| < vBar := by
  have hε_pos : 0 < vBar / (σ + rho Ξ) := by
    have : 0 < σ + rho Ξ := by linarith
    positivity
  rw [iocOptForwardVel_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hρ,
    abs_of_pos hε_pos, abs_of_nonneg (derivInv_nonneg admissibleCostPenalty_relay _)]
  have h1 : derivInv 1 relayEtaDeriv ((vBar / (σ + rho Ξ)) * |lieDerivBarG1 Ξ|) *
      |Real.sign (lieDerivBarG1 Ξ)| ≤ 1 :=
    le_trans
      (mul_le_of_le_one_right (derivInv_nonneg admissibleCostPenalty_relay _)
        (abs_sign_le_one_ex _))
      (derivInv_relay_lt_one _).le
  have hratio : rho Ξ * (vBar / (σ + rho Ξ)) < vBar := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  calc rho Ξ * (vBar / (σ + rho Ξ)) *
          derivInv 1 relayEtaDeriv ((vBar / (σ + rho Ξ)) * |lieDerivBarG1 Ξ|) *
          |Real.sign (lieDerivBarG1 Ξ)|
      = (rho Ξ * (vBar / (σ + rho Ξ))) *
          (derivInv 1 relayEtaDeriv ((vBar / (σ + rho Ξ)) * |lieDerivBarG1 Ξ|) *
            |Real.sign (lieDerivBarG1 Ξ)|) := by ring
    _ ≤ rho Ξ * (vBar / (σ + rho Ξ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hρ (div_nonneg hv.le (by linarith)))
    _ < vBar := by linarith

/-- **Example 4 (Actuator saturation bound for $\omega^*$)**: with
$\varepsilon_2 = \overline{\omega}$, $|\omega^*(\Xi)| < \overline{\omega}$ everywhere. -/
theorem abs_iocOptSteerRate_relay_lt {ωBar : ℝ} (hω : 0 < ωBar) (Ξ : PolarState) :
    |iocOptSteerRate 1 relayEtaDeriv (fun _ ↦ ωBar) Ξ| < ωBar := by
  rw [iocOptSteerRate_def, abs_mul, abs_mul, abs_neg, abs_of_pos hω,
    abs_of_nonneg (derivInv_nonneg admissibleCostPenalty_relay _), mul_assoc]
  have h1 : derivInv 1 relayEtaDeriv (ωBar * |lieDerivG2 Ξ|) * |Real.sign (lieDerivG2 Ξ)| < 1 :=
    lt_of_le_of_lt
      (mul_le_of_le_one_right (derivInv_nonneg admissibleCostPenalty_relay _)
        (abs_sign_le_one_ex _))
      (derivInv_relay_lt_one _)
  simpa using mul_lt_mul_of_pos_left h1 hω

/-! ### Section V: Infinite Gain Margin $(0, \infty)$ and Actuator Saturation -/

/-- **Section V (Infinite gain margin $(0, \infty)$ — strict Lyapunov decay)**: for every
$b_1, b_2 > 0$, the inverse optimal feedback `(v^*, ω^*)` maintains $\dot{V}(\Xi) < 0$ for all
$\Xi \neq 0$ with $\rho(\Xi) \ge 0$. -/
theorem gainMargin_infinite_opt_lieDeriv_neg {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) (hΞ : Ξ ≠ 0) :
    lieDerivBarG1 Ξ * (b₁ * iocOptScaledVel a₁ η₁' ε₁ Ξ) +
      lieDerivG2 Ξ * (b₂ * iocOptSteerRate a₂ η₂' ε₂ Ξ) < 0 := by
  have ht1 : lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ ≤ 0 := by
    rw [iocOptScaledVel_def]
    calc lieDerivBarG1 Ξ *
            (-ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ))
        = -(ε₁ Ξ * |lieDerivBarG1 Ξ| * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) := by
            have := mul_sign_self_ex (lieDerivBarG1 Ξ); linear_combination
              (-ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) * this
      _ ≤ 0 := neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (hε₁ Ξ hρ).le (abs_nonneg _)) (derivInv_nonneg h₁ _))
  have ht2 : lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ ≤ 0 := by
    rw [iocOptSteerRate_def]
    calc lieDerivG2 Ξ *
            (-ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ))
        = -(ε₂ Ξ * |lieDerivG2 Ξ| * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) := by
            have := mul_sign_self_ex (lieDerivG2 Ξ); linear_combination
              (-ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) * this
      _ ≤ 0 := neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (hε₂ Ξ hρ).le (abs_nonneg _)) (derivInv_nonneg h₂ _))
  have hsum := theorem1_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hρ hΞ
  have hmin : min b₁ b₂ * (lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ +
      lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ) < 0 :=
    mul_neg_of_pos_of_neg (lt_min hb₁ hb₂) hsum
  have hle1 : b₁ * (lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ) ≤
      min b₁ b₂ * (lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ) :=
    mul_le_mul_of_nonpos_right (min_le_left b₁ b₂) ht1
  have hle2 : b₂ * (lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ) ≤
      min b₁ b₂ * (lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ) :=
    mul_le_mul_of_nonpos_right (min_le_right b₁ b₂) ht2
  linarith

/-- **Section V (Infinite gain margin $(0, \infty)$ — Global Asymptotic Stability)**: for every
$b_1, b_2 > 0$, the inverse optimal feedback `(v^*, ω^*)` globally asymptotically stabilizes the
perturbed unicycle $\dot{\Xi} = b_1 g_1(\Xi) v^* + b_2 g_2 \omega^*$ on
$\{\rho > 0\} \times \mathbb{R}^2$. -/
theorem gainMargin_infinite_opt_gas {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (perturbedPlantRhs b₁ b₂ (Ξ t) (iocOptForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) :=
  desingularized_feedback_gas
    (W := fun x ↦ -(lieDerivBarG1 x * (b₁ * iocOptScaledVel a₁ η₁' ε₁ x) +
      lieDerivG2 x * (b₂ * iocOptSteerRate a₂ η₂' ε₂ x)))
    ((continuousOn_const (c := b₁)).mul (continuousOn_iocOptScaledVel h₁ hcε₁))
    ((continuousOn_const (c := b₂)).mul (continuousOn_iocOptSteerRate h₂ hcε₂))
    ((continuous_lieDerivBarG1.continuousOn.mul
        ((continuousOn_const (c := b₁)).mul (continuousOn_iocOptScaledVel h₁ hcε₁))).add
      (continuous_lieDerivG2.continuousOn.mul
        ((continuousOn_const (c := b₂)).mul (continuousOn_iocOptSteerRate h₂ hcε₂)))).neg
    (fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · linarith [gainMargin_infinite_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0])
    (fun x hx ↦ ⟨fun _ ↦ by
      by_contra hx0
      linarith [gainMargin_infinite_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0],
      fun hx0 ↦ by simp [hx0]⟩)
    (fun _ _ ↦ by simp only [Pi.mul_apply]; ring) hρ0
    (fun t ht ↦ (hΞ t ht).congr_deriv (by
      rw [perturbedPlantRhs_eq_polarUnicycleRhs, iocOptForwardVel_def]
      simp only [Pi.mul_apply]
      congr 1; ring))

/-- Alias matching the Section V infinite gain margin `(0, ∞)` GAS theorem name for `(v^*, ω^*)`. -/
theorem gainMargin_infinite_gas {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (perturbedPlantRhs b₁ b₂ (Ξ t) (iocOptForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) :=
  gainMargin_infinite_opt_gas h₁ h₂ hε₁ hε₂ hcε₁ hcε₂ hb₁ hb₂ hρ0 hΞ

/-- **Section V (Infinite gain margin $(0, \infty)$ — global trajectory existence for
$(v^*, \omega^*)$)**: for every $b_1, b_2 > 0$ and every initial state $\Xi_0$ with
$\rho(\Xi_0) > 0$, there exists a global forward closed-loop solution to the perturbed plant
staying in $\{\rho > 0\}$, satisfying $V(\Xi(t)) \le V(\Xi_0)$, and converging to $0$. -/
theorem gainMargin_infinite_opt_exists_global_solution {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {Ξ₀ : PolarState} (hρ0 : 0 < rho Ξ₀) :
    ∃ Ξ : ℝ → PolarState,
      Ξ 0 = Ξ₀ ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      ODE.IsGlobalForwardODESol
        (fun x ↦ perturbedPlantRhs b₁ b₂ x
          (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x))
        {x | 0 < rho x} Ξ₀ Ξ ∧
      (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
      Tendsto Ξ atTop (𝓝 0) := by
  have hsol := desingularized_feedback_exists_global_solution
    (u₁ := fun x ↦ b₁ * iocOptScaledVel a₁ η₁' ε₁ x)
    (u₂ := fun x ↦ b₂ * iocOptSteerRate a₂ η₂' ε₂ x)
    (W := fun x ↦ -(lieDerivBarG1 x * (b₁ * iocOptScaledVel a₁ η₁' ε₁ x) +
      lieDerivG2 x * (b₂ * iocOptSteerRate a₂ η₂' ε₂ x)))
    ((continuousOn_const (c := b₁)).mul (continuousOn_iocOptScaledVel h₁ hcε₁))
    ((continuousOn_const (c := b₂)).mul (continuousOn_iocOptSteerRate h₂ hcε₂))
    ((continuous_lieDerivBarG1.continuousOn.mul
        ((continuousOn_const (c := b₁)).mul (continuousOn_iocOptScaledVel h₁ hcε₁))).add
      (continuous_lieDerivG2.continuousOn.mul
        ((continuousOn_const (c := b₂)).mul (continuousOn_iocOptSteerRate h₂ hcε₂)))).neg
    (fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · linarith [gainMargin_infinite_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0])
    (fun x hx ↦ ⟨fun _ ↦ by
      by_contra hx0
      linarith [gainMargin_infinite_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0],
      fun hx0 ↦ by simp [hx0]⟩)
    (fun _ _ ↦ by ring) hρ0
  have heq : (fun x ↦ polarUnicycleRhs x (rho x * (b₁ * iocOptScaledVel a₁ η₁' ε₁ x))
        (b₂ * iocOptSteerRate a₂ η₂' ε₂ x)) =
      fun x ↦ perturbedPlantRhs b₁ b₂ x
        (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x) := by
    funext x
    rw [perturbedPlantRhs_eq_polarUnicycleRhs, iocOptForwardVel_def]
    congr 1; ring
  simpa only [heq] using hsol

/-- **Section V (Infinite gain margin $(0, \infty)$ for stabilizing law $(v, \omega)$)**:
for every $b_1, b_2 > 0$, the stabilizing feedback `(v, ω)` in Eq. `(10)` maintains
$\dot{V}(\Xi) < 0$ for all $\Xi \neq 0$ with $\rho(\Xi) \ge 0$. -/
theorem gainMargin_infinite_stab_lieDeriv_neg {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) (hΞ : Ξ ≠ 0) :
    lieDerivBarG1 Ξ * (b₁ * iocStabScaledVel a₁ η₁' ε₁ Ξ) +
      lieDerivG2 Ξ * (b₂ * iocStabSteerRate a₂ η₂' ε₂ Ξ) < 0 := by
  have ht1 : lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ ≤ 0 := by
    rw [iocStabScaledVel_def]
    have hmul : lieDerivBarG1 Ξ *
        (-ε₁ Ξ * legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ)) =
        -(ε₁ Ξ * |lieDerivBarG1 Ξ| * legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) := by
      have := mul_sign_self_ex (lieDerivBarG1 Ξ)
      linear_combination (-ε₁ Ξ * legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) * this
    rw [hmul, mul_legendreQuot_eq a₁ η₁' (mul_nonneg (hε₁ Ξ hρ).le (abs_nonneg _))]
    exact neg_nonpos.mpr (legendreTransform_nonneg h₁ _)
  have ht2 : lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ ≤ 0 := by
    rw [iocStabSteerRate_def]
    have hmul : lieDerivG2 Ξ *
        (-ε₂ Ξ * legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ)) =
        -(ε₂ Ξ * |lieDerivG2 Ξ| * legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) := by
      have := mul_sign_self_ex (lieDerivG2 Ξ)
      linear_combination (-ε₂ Ξ * legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) * this
    rw [hmul, mul_legendreQuot_eq a₂ η₂' (mul_nonneg (hε₂ Ξ hρ).le (abs_nonneg _))]
    exact neg_nonpos.mpr (legendreTransform_nonneg h₂ _)
  have hsum := theorem1_stab_lieDeriv_neg h₁ h₂ hε₁ hε₂ hρ hΞ
  have hmin : min b₁ b₂ * (lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ +
      lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ) < 0 :=
    mul_neg_of_pos_of_neg (lt_min hb₁ hb₂) hsum
  have hle1 : b₁ * (lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ) ≤
      min b₁ b₂ * (lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ) :=
    mul_le_mul_of_nonpos_right (min_le_left b₁ b₂) ht1
  have hle2 : b₂ * (lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ) ≤
      min b₁ b₂ * (lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ) :=
    mul_le_mul_of_nonpos_right (min_le_right b₁ b₂) ht2
  linarith

/-- **Section V (Infinite gain margin $(0, \infty)$ — GAS for stabilizing law $(v, \omega)$)**:
for every $b_1, b_2 > 0$, the stabilizing feedback `(v, ω)` in Eq. `(10)` globally asymptotically
stabilizes the perturbed unicycle $\dot{\Xi} = b_1 g_1(\Xi) v + b_2 g_2 \omega$ on
$\{\rho > 0\} \times \mathbb{R}^2$. -/
theorem gainMargin_infinite_stab_gas {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (perturbedPlantRhs b₁ b₂ (Ξ t) (iocStabForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocStabSteerRate a₂ η₂' ε₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) :=
  desingularized_feedback_gas
    (W := fun x ↦ -(lieDerivBarG1 x * (b₁ * iocStabScaledVel a₁ η₁' ε₁ x) +
      lieDerivG2 x * (b₂ * iocStabSteerRate a₂ η₂' ε₂ x)))
    ((continuousOn_const (c := b₁)).mul (continuousOn_iocStabScaledVel h₁ hcε₁))
    ((continuousOn_const (c := b₂)).mul (continuousOn_iocStabSteerRate h₂ hcε₂))
    ((continuous_lieDerivBarG1.continuousOn.mul
        ((continuousOn_const (c := b₁)).mul (continuousOn_iocStabScaledVel h₁ hcε₁))).add
      (continuous_lieDerivG2.continuousOn.mul
        ((continuousOn_const (c := b₂)).mul (continuousOn_iocStabSteerRate h₂ hcε₂)))).neg
    (fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · linarith [gainMargin_infinite_stab_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0])
    (fun x hx ↦ ⟨fun _ ↦ by
      by_contra hx0
      linarith [gainMargin_infinite_stab_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0],
      fun hx0 ↦ by simp [hx0]⟩)
    (fun _ _ ↦ by simp only [Pi.mul_apply]; ring) hρ0
    (fun t ht ↦ (hΞ t ht).congr_deriv (by
      rw [perturbedPlantRhs_eq_polarUnicycleRhs, iocStabForwardVel_def]
      simp only [Pi.mul_apply]
      congr 1; ring))

/-- **Section V (Infinite gain margin $(0, \infty)$ — global trajectory existence for
stabilizing law $(v, \omega)$)**: for every $b_1, b_2 > 0$ and every initial state $\Xi_0$ with
$\rho(\Xi_0) > 0$, there exists a global forward closed-loop solution to the perturbed plant
staying in $\{\rho > 0\}$, satisfying $V(\Xi(t)) \le V(\Xi_0)$, and converging to $0$. -/
theorem gainMargin_infinite_stab_exists_global_solution {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {Ξ₀ : PolarState} (hρ0 : 0 < rho Ξ₀) :
    ∃ Ξ : ℝ → PolarState,
      Ξ 0 = Ξ₀ ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      ODE.IsGlobalForwardODESol
        (fun x ↦ perturbedPlantRhs b₁ b₂ x
          (iocStabForwardVel a₁ η₁' ε₁ x) (iocStabSteerRate a₂ η₂' ε₂ x))
        {x | 0 < rho x} Ξ₀ Ξ ∧
      (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
      Tendsto Ξ atTop (𝓝 0) := by
  have hsol := desingularized_feedback_exists_global_solution
    (u₁ := fun x ↦ b₁ * iocStabScaledVel a₁ η₁' ε₁ x)
    (u₂ := fun x ↦ b₂ * iocStabSteerRate a₂ η₂' ε₂ x)
    (W := fun x ↦ -(lieDerivBarG1 x * (b₁ * iocStabScaledVel a₁ η₁' ε₁ x) +
      lieDerivG2 x * (b₂ * iocStabSteerRate a₂ η₂' ε₂ x)))
    ((continuousOn_const (c := b₁)).mul (continuousOn_iocStabScaledVel h₁ hcε₁))
    ((continuousOn_const (c := b₂)).mul (continuousOn_iocStabSteerRate h₂ hcε₂))
    ((continuous_lieDerivBarG1.continuousOn.mul
        ((continuousOn_const (c := b₁)).mul (continuousOn_iocStabScaledVel h₁ hcε₁))).add
      (continuous_lieDerivG2.continuousOn.mul
        ((continuousOn_const (c := b₂)).mul (continuousOn_iocStabSteerRate h₂ hcε₂)))).neg
    (fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · linarith [gainMargin_infinite_stab_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0])
    (fun x hx ↦ ⟨fun _ ↦ by
      by_contra hx0
      linarith [gainMargin_infinite_stab_lieDeriv_neg h₁ h₂ hε₁ hε₂ hb₁ hb₂ hx hx0],
      fun hx0 ↦ by simp [hx0]⟩)
    (fun _ _ ↦ by ring) hρ0
  have heq : (fun x ↦ polarUnicycleRhs x (rho x * (b₁ * iocStabScaledVel a₁ η₁' ε₁ x))
        (b₂ * iocStabSteerRate a₂ η₂' ε₂ x)) =
      fun x ↦ perturbedPlantRhs b₁ b₂ x
        (iocStabForwardVel a₁ η₁' ε₁ x) (iocStabSteerRate a₂ η₂' ε₂ x) := by
    funext x
    rw [perturbedPlantRhs_eq_polarUnicycleRhs, iocStabForwardVel_def]
    congr 1; ring
  simpa only [heq] using hsol

/-- **Section V (Quadratic gain scaling identity)**: under any input gain perturbation
$b_1, b_2 > 0$, the quadratic inverse optimal controller with gains $(\varepsilon_1, \varepsilon_2)$
produces the exact same closed-loop vector field as the nominal unicycle controlled by the
rescaled quadratic inverse optimal controller with gains
$(\sqrt{b_1}\,\varepsilon_1, \sqrt{b_2}\,\varepsilon_2)$ on $\{\rho \ge 0\}$. -/
theorem quad_gain_scaling_inverse_optimal {ε₁ ε₂ : PolarState → ℝ}
    (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x) (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    perturbedPlantRhs b₁ b₂ Ξ
      (iocOptForwardVel ⊤ quadEta' ε₁ Ξ) (iocOptSteerRate ⊤ quadEta' ε₂ Ξ) =
    polarUnicycleRhs Ξ
      (iocOptForwardVel ⊤ quadEta' (fun x ↦ Real.sqrt b₁ * ε₁ x) Ξ)
      (iocOptSteerRate ⊤ quadEta' (fun x ↦ Real.sqrt b₂ * ε₂ x) Ξ) := by
  have h1 : ∀ x, 0 ≤ rho x → 0 ≤ Real.sqrt b₁ * ε₁ x := fun x hx ↦
    mul_nonneg (Real.sqrt_nonneg _) (hε₁ x hx)
  have h2 : ∀ x, 0 ≤ rho x → 0 ≤ Real.sqrt b₂ * ε₂ x := fun x hx ↦
    mul_nonneg (Real.sqrt_nonneg _) (hε₂ x hx)
  rw [perturbedPlantRhs_eq_polarUnicycleRhs,
    iocOptForwardVel_quad hε₁ hρ, iocOptSteerRate_quad hε₂ hρ,
    iocOptForwardVel_quad h1 hρ, iocOptSteerRate_quad h2 hρ]
  congr 1
  · calc b₁ * (-rho Ξ * (ε₁ Ξ) ^ 2 * lieDerivBarG1 Ξ)
        = -rho Ξ * ((Real.sqrt b₁) ^ 2 * (ε₁ Ξ) ^ 2) * lieDerivBarG1 Ξ := by
            rw [Real.sq_sqrt hb₁.le]; ring
      _ = -rho Ξ * (Real.sqrt b₁ * ε₁ Ξ) ^ 2 * lieDerivBarG1 Ξ := by ring
  · calc b₂ * (-(ε₂ Ξ) ^ 2 * lieDerivG2 Ξ)
        = -((Real.sqrt b₂) ^ 2 * (ε₂ Ξ) ^ 2) * lieDerivG2 Ξ := by
            rw [Real.sq_sqrt hb₂.le]; ring
      _ = -(Real.sqrt b₂ * ε₂ Ξ) ^ 2 * lieDerivG2 Ξ := by ring

/-- **Section V (Descent sign alignment)**: regardless of gain magnitudes or saturation bounds,
the inverse optimal feedback always acts in the descent direction opposite to
$(L_{\bar{g}_1}V(\Xi), L_{g_2}V(\Xi))$ on $\{\rho \ge 0\}$. -/
theorem ioc_sign_alignment {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ ≤ 0 ∧
    lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ ≤ 0 ∧
    (0 < lieDerivBarG1 Ξ → 0 < rho Ξ → iocOptForwardVel a₁ η₁' ε₁ Ξ < 0) ∧
    (lieDerivBarG1 Ξ < 0 → 0 < rho Ξ → 0 < iocOptForwardVel a₁ η₁' ε₁ Ξ) ∧
    (0 < lieDerivG2 Ξ → iocOptSteerRate a₂ η₂' ε₂ Ξ < 0) ∧
    (lieDerivG2 Ξ < 0 → 0 < iocOptSteerRate a₂ η₂' ε₂ Ξ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iocOptScaledVel_def]
    calc lieDerivBarG1 Ξ *
            (-ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) * Real.sign (lieDerivBarG1 Ξ))
        = -(ε₁ Ξ * |lieDerivBarG1 Ξ| * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) := by
            have := mul_sign_self_ex (lieDerivBarG1 Ξ); linear_combination
              (-ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) * this
      _ ≤ 0 := neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (hε₁ Ξ hρ).le (abs_nonneg _)) (derivInv_nonneg h₁ _))
  · rw [iocOptSteerRate_def]
    calc lieDerivG2 Ξ *
            (-ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) * Real.sign (lieDerivG2 Ξ))
        = -(ε₂ Ξ * |lieDerivG2 Ξ| * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) := by
            have := mul_sign_self_ex (lieDerivG2 Ξ); linear_combination
              (-ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) * this
      _ ≤ 0 := neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (hε₂ Ξ hρ).le (abs_nonneg _)) (derivInv_nonneg h₂ _))
  · intro hg hρ_pos
    rw [iocOptForwardVel_eq, Real.sign_of_pos hg, mul_one]
    have hd : 0 < derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) :=
      (derivInv_pos_iff h₁ _).mpr (mul_pos (hε₁ Ξ hρ) (abs_pos.mpr hg.ne'))
    have hp : 0 < rho Ξ * ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) :=
      mul_pos (mul_pos hρ_pos (hε₁ Ξ hρ)) hd
    linarith
  · intro hg hρ_pos
    rw [iocOptForwardVel_eq, Real.sign_of_neg hg]
    have hd : 0 < derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) :=
      (derivInv_pos_iff h₁ _).mpr (mul_pos (hε₁ Ξ hρ) (abs_pos.mpr hg.ne))
    have hp : 0 < rho Ξ * ε₁ Ξ * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) :=
      mul_pos (mul_pos hρ_pos (hε₁ Ξ hρ)) hd
    linarith
  · intro hg
    rw [iocOptSteerRate_def, Real.sign_of_pos hg, mul_one]
    have hd : 0 < derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) :=
      (derivInv_pos_iff h₂ _).mpr (mul_pos (hε₂ Ξ hρ) (abs_pos.mpr hg.ne'))
    have hp : 0 < ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) := mul_pos (hε₂ Ξ hρ) hd
    linarith
  · intro hg
    rw [iocOptSteerRate_def, Real.sign_of_neg hg]
    have hd : 0 < derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) :=
      (derivInv_pos_iff h₂ _).mpr (mul_pos (hε₂ Ξ hρ) (abs_pos.mpr hg.ne))
    have hp : 0 < ε₂ Ξ * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) := mul_pos (hε₂ Ξ hρ) hd
    linarith

/-- **Section V (Arbitrarily low actuator saturation)**: for any positive actuator limits
$\overline{v} > 0$ and $\overline{\omega} > 0$, there exist admissible cost penalties and
continuous positive gains $(\varepsilon_1, \varepsilon_2)$ on $\{\rho \ge 0\}$ whose inverse
optimal feedback satisfies $|v^*(\Xi)| < \overline{v}$ for all $\rho(\Xi) \ge 0$ and
$|\omega^*(\Xi)| < \overline{\omega}$ everywhere, and for every initial state $\Xi_0$ with
$\rho(\Xi_0) > 0$, admits a global forward closed-loop trajectory in $\{\rho > 0\}$ converging to
$0$. -/
theorem arbitrarily_low_saturation_existence {vBar ωBar : ℝ} (hv : 0 < vBar) (hω : 0 < ωBar) :
    ∃ (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ),
      AdmissibleCostPenalty a₁ η₁ η₁' ∧
      AdmissibleCostPenalty a₂ η₂ η₂' ∧
      (∀ x, 0 ≤ rho x → 0 < ε₁ x) ∧ (∀ x, 0 ≤ rho x → 0 < ε₂ x) ∧
      ContinuousOn ε₁ {x | 0 ≤ rho x} ∧ ContinuousOn ε₂ {x | 0 ≤ rho x} ∧
      (∀ x, 0 ≤ rho x → |iocOptForwardVel a₁ η₁' ε₁ x| < vBar) ∧
      (∀ x, |iocOptSteerRate a₂ η₂' ε₂ x| < ωBar) ∧
      (∀ Ξ₀ : PolarState, 0 < rho Ξ₀ →
        ∃ Ξ : ℝ → PolarState,
          Ξ 0 = Ξ₀ ∧
          (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
          ODE.IsGlobalForwardODESol
            (fun x ↦ polarUnicycleRhs x
              (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x))
            {x | 0 < rho x} Ξ₀ Ξ ∧
          (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
          Tendsto Ξ atTop (𝓝 0)) := by
  have hε₁_pos : ∀ x : PolarState, 0 ≤ rho x → 0 < (vBar / (1 + rho x)) * (2 / Real.pi) :=
    fun x hx ↦ by
      have : 0 < 1 + rho x := by linarith
      positivity
  have hε₁_cont : ContinuousOn (fun x : PolarState ↦ (vBar / (1 + rho x)) * (2 / Real.pi))
      {x | 0 ≤ rho x} :=
    ((continuousOn_const (c := vBar)).div
      ((continuousOn_const (c := (1 : ℝ))).add continuous_rho.continuousOn)
      fun x (hx : 0 ≤ rho x) ↦ by simp only [Pi.add_apply]; linarith).mul continuousOn_const
  have hε₂_pos : ∀ x : PolarState, 0 ≤ rho x → 0 < 2 * ωBar / Real.pi := fun _ _ ↦ by positivity
  refine ⟨aLogCos, aLogCos, logCosEta, logCosEta', logCosEta, logCosEta',
    fun x ↦ (vBar / (1 + rho x)) * (2 / Real.pi),
    fun _ ↦ 2 * ωBar / Real.pi,
    admissibleCostPenalty_logCos, admissibleCostPenalty_logCos,
    hε₁_pos, hε₂_pos, hε₁_cont, continuousOn_const,
    fun x hx ↦ abs_iocOptForwardVel_logCos_lt hv zero_lt_one hx,
    fun x ↦ abs_iocOptSteerRate_logCos_lt hω x,
    fun _ hρ0 ↦ theorem1_opt_exists_global_solution admissibleCostPenalty_logCos
      admissibleCostPenalty_logCos hε₁_pos hε₂_pos hε₁_cont continuousOn_const hρ0⟩

/-- **Section V (Global trajectory existence under arbitrarily low actuator saturation)**:
companion existence statement for any positive actuator limits $\overline{v}, \overline{\omega} > 0$
and any initial state $\Xi_0$ with $\rho(\Xi_0) > 0$. -/
theorem arbitrarily_low_saturation_exists_global_solution {vBar ωBar : ℝ}
    (hv : 0 < vBar) (hω : 0 < ωBar) :
    ∃ (a₁ a₂ : EReal) (η₁ η₁' η₂ η₂' : ℝ → ℝ) (ε₁ ε₂ : PolarState → ℝ),
      AdmissibleCostPenalty a₁ η₁ η₁' ∧
      AdmissibleCostPenalty a₂ η₂ η₂' ∧
      (∀ x, 0 ≤ rho x → 0 < ε₁ x) ∧ (∀ x, 0 ≤ rho x → 0 < ε₂ x) ∧
      ContinuousOn ε₁ {x | 0 ≤ rho x} ∧ ContinuousOn ε₂ {x | 0 ≤ rho x} ∧
      (∀ x, 0 ≤ rho x → |iocOptForwardVel a₁ η₁' ε₁ x| < vBar) ∧
      (∀ x, |iocOptSteerRate a₂ η₂' ε₂ x| < ωBar) ∧
      (∀ Ξ₀ : PolarState, 0 < rho Ξ₀ →
        ∃ Ξ : ℝ → PolarState,
          Ξ 0 = Ξ₀ ∧
          (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
          ODE.IsGlobalForwardODESol
            (fun x ↦ polarUnicycleRhs x
              (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x))
            {x | 0 < rho x} Ξ₀ Ξ ∧
          (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
          Tendsto Ξ atTop (𝓝 0)) :=
  arbitrarily_low_saturation_existence hv hω

end Papers.arxiv_2509_25563

end

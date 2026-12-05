module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphanie M. C. Abo, Ruth E. Baker,
   "Survival and invasion dynamics in cell populations: an analytical framework for threshold
   behaviour in nonlinear age-structured models", arXiv:2511.17279 (v1),
   https://arxiv.org/abs/2511.17279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2511_17279.Model

/-!
# Travelling Waves, Dispersion Relations, and Invasion Speed Thresholds

Formalization of Section 5 (`sec:travelling-waves`), Table 5 (`tab:wave-speed-summary`), and
Supplementary Materials Section SM4 of Abo & Baker (`arXiv:2511.17279v1`):

- Effective low-density growth rates `r_eff`, moment-linearised wave speed upper bounds
  `c_lin = 2 √(κ r_eff)`, and Table 5 invasion conditions across Cases 1, 1b, 2, 3, 4, and 5.
- Persistence–invasion duality: `c_lin > 0` iff the non-spatial survival condition holds.
- Moment-system characteristic polynomial real-root criterion and the SM4 `6 × 6` Jacobian
  characteristic polynomial factorization for Case 5.
- Separable travelling-wave reduction `φ(a, z) = A(a) e^{-λ z}` of the linearised age-structured
  PDE and renewal boundary condition to the dispersion relation `K(c λ - κ λ²) = 1`
  (Equations (5.4)–(5.7)), together with its explicit evaluation for Cases 4–5 (Equation (5.9),
  (SM4.7)).
- Exact minimal wave speeds `c_min = c_lin` for age-independent Cases 1 and 1b (Equations (5.11),
  (5.13)) and strict wave-speed slowing `c_min < c_lin` for age-dependent Cases 2–5.
-/

open MeasureTheory Set Filter Real
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2511_17279

/-- Effective low-density linear growth rate `r_eff` appearing in `c_lin = 2 √(κ r_eff)`
(Table 5). -/
noncomputable def effectiveLinearGrowth (c : ModelCase) (p : CaseParams) : ℝ :=
  match c with
  | .case1 => p.β - p.μ
  | .case1b => p.β
  | .case2 => 2 * p.β - p.μ - p.α
  | .case3 => Real.sqrt (2 * p.β) - p.μ - p.α
  | .case4 => Real.sqrt (2 * p.β) - p.α
  | .case5 => Real.sqrt (2 * p.β) - p.α

@[simp] lemma effectiveLinearGrowth_case1 (p : CaseParams) :
    effectiveLinearGrowth .case1 p = p.β - p.μ := rfl

@[simp] lemma effectiveLinearGrowth_case1b (p : CaseParams) :
    effectiveLinearGrowth .case1b p = p.β := rfl

@[simp] lemma effectiveLinearGrowth_case2 (p : CaseParams) :
    effectiveLinearGrowth .case2 p = 2 * p.β - p.μ - p.α := rfl

@[simp] lemma effectiveLinearGrowth_case3 (p : CaseParams) :
    effectiveLinearGrowth .case3 p = Real.sqrt (2 * p.β) - p.μ - p.α := rfl

@[simp] lemma effectiveLinearGrowth_case4 (p : CaseParams) :
    effectiveLinearGrowth .case4 p = Real.sqrt (2 * p.β) - p.α := rfl

@[simp] lemma effectiveLinearGrowth_case5 (p : CaseParams) :
    effectiveLinearGrowth .case5 p = Real.sqrt (2 * p.β) - p.α := rfl

/-- Moment-system linearised invasion speed bound `c_lin = 2 √(κ r_eff)` (Table 5). -/
noncomputable def cLin (c : ModelCase) (p : CaseParams) (κ : ℝ) : ℝ :=
  2 * Real.sqrt (κ * effectiveLinearGrowth c p)

lemma cLin_def (c : ModelCase) (p : CaseParams) (κ : ℝ) :
    cLin c p κ = 2 * Real.sqrt (κ * effectiveLinearGrowth c p) := rfl

/-- Parameter condition for positive invasion speed / persistence across Cases 1–5 (Table 5). -/
def invasionCondition (c : ModelCase) (p : CaseParams) : Prop :=
  match c with
  | .case1 => p.μ < p.β
  | .case1b => 0 < p.β
  | .case2 => p.μ + p.α < 2 * p.β
  | .case3 => (p.μ + p.α) ^ 2 < 2 * p.β
  | .case4 => p.α ^ 2 < 2 * p.β
  | .case5 => p.α ^ 2 < 2 * p.β

@[simp] lemma invasionCondition_case1 (p : CaseParams) :
    invasionCondition .case1 p ↔ p.μ < p.β := Iff.rfl

@[simp] lemma invasionCondition_case1b (p : CaseParams) :
    invasionCondition .case1b p ↔ 0 < p.β := Iff.rfl

@[simp] lemma invasionCondition_case2 (p : CaseParams) :
    invasionCondition .case2 p ↔ p.μ + p.α < 2 * p.β := Iff.rfl

@[simp] lemma invasionCondition_case3 (p : CaseParams) :
    invasionCondition .case3 p ↔ (p.μ + p.α) ^ 2 < 2 * p.β := Iff.rfl

@[simp] lemma invasionCondition_case4 (p : CaseParams) :
    invasionCondition .case4 p ↔ p.α ^ 2 < 2 * p.β := Iff.rfl

@[simp] lemma invasionCondition_case5 (p : CaseParams) :
    invasionCondition .case5 p ↔ p.α ^ 2 < 2 * p.β := Iff.rfl

/-- Characteristic dispersion kernel integral
`K(Λ) = 2 ∫₀^∞ β(a, 0) exp(-Λ a - ∫₀^a (μ(s, 0) + β(s, 0)) ds) da` (Equation (5.7)). -/
noncomputable def dispersionKernelIntegral (c : ModelCase) (p : CaseParams) (Λ : ℝ) : ℝ :=
  2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a 0 *
    Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0))

lemma dispersionKernelIntegral_def (c : ModelCase) (p : CaseParams) (Λ : ℝ) :
    dispersionKernelIntegral c p Λ =
      2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a 0 *
        Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) := rfl

/-- Dispersion relation `K(c λ - κ λ²) = 1` for exponential travelling-wave modes
`φ(a, z) = A(a) e^{-λ z}` (Equation (5.7)). -/
def satisfiesDispersion (c : ModelCase) (p : CaseParams) (κ speed lam : ℝ) : Prop :=
  dispersionKernelIntegral c p (speed * lam - κ * lam ^ 2) = 1

lemma satisfiesDispersion_def (c : ModelCase) (p : CaseParams) (κ speed lam : ℝ) :
    satisfiesDispersion c p κ speed lam ↔
      dispersionKernelIntegral c p (speed * lam - κ * lam ^ 2) = 1 := Iff.rfl

/-- Exact minimal travelling-wave speed `c_min = inf { c > 0 | ∃ λ > 0, K(c λ - κ λ²) = 1 }`
(Section 5.2). -/
noncomputable def minimalWaveSpeed (c : ModelCase) (p : CaseParams) (κ : ℝ) : ℝ :=
  sInf {speed : ℝ | 0 < speed ∧ ∃ lam > 0, satisfiesDispersion c p κ speed lam}

lemma minimalWaveSpeed_def (c : ModelCase) (p : CaseParams) (κ : ℝ) :
    minimalWaveSpeed c p κ =
      sInf {speed : ℝ | 0 < speed ∧ ∃ lam > 0, satisfiesDispersion c p κ speed lam} := rfl

/-- **Persistence–invasion duality (effective growth rate)**: For positive parameters, the
effective linear growth rate `r_eff` is strictly positive if and only if the Table 5 invasion /
non-spatial survival condition holds. -/
theorem effectiveLinearGrowth_pos_iff_invasionCondition (c : ModelCase) (p : CaseParams)
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) :
    0 < effectiveLinearGrowth c p ↔ invasionCondition c p := by
  cases c with
  | case1 => exact sub_pos
  | case1b => exact Iff.rfl
  | case2 =>
    simp only [effectiveLinearGrowth_case2, invasionCondition_case2]
    constructor <;> intro h <;> linarith
  | case3 =>
    simp only [effectiveLinearGrowth_case3, invasionCondition_case3]
    have h2β : 0 ≤ 2 * p.β := by linarith
    have hμα : 0 ≤ p.μ + p.α := by linarith
    have hsq : Real.sqrt (2 * p.β) ^ 2 = 2 * p.β := Real.sq_sqrt h2β
    have hrt : 0 ≤ Real.sqrt (2 * p.β) := Real.sqrt_nonneg _
    constructor
    · intro h
      have hlt : p.μ + p.α < Real.sqrt (2 * p.β) := by linarith
      nlinarith
    · intro h
      have hlt : p.μ + p.α < Real.sqrt (2 * p.β) := by nlinarith
      linarith
  | case4 | case5 =>
    simp only [effectiveLinearGrowth_case4, effectiveLinearGrowth_case5,
      invasionCondition_case4, invasionCondition_case5]
    have h2β : 0 ≤ 2 * p.β := by linarith
    have hα0 : 0 ≤ p.α := hα.le
    have hsq : Real.sqrt (2 * p.β) ^ 2 = 2 * p.β := Real.sq_sqrt h2β
    have hrt : 0 ≤ Real.sqrt (2 * p.β) := Real.sqrt_nonneg _
    constructor
    · intro h
      have hlt : p.α < Real.sqrt (2 * p.β) := by linarith
      nlinarith
    · intro h
      have hlt : p.α < Real.sqrt (2 * p.β) := by nlinarith
      linarith

/-- **Persistence–invasion duality (linear wave speed)**: For `κ > 0` and positive parameters,
`c_lin > 0` if and only if the Table 5 invasion / survival condition holds. -/
theorem cLin_pos_iff_invasionCondition (c : ModelCase) (p : CaseParams) (κ : ℝ)
    (hκ : 0 < κ) (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) :
    0 < cLin c p κ ↔ invasionCondition c p := by
  rw [cLin_def, ← effectiveLinearGrowth_pos_iff_invasionCondition c p hβ hμ hα]
  constructor
  · intro h
    have hrt : 0 < Real.sqrt (κ * effectiveLinearGrowth c p) := by linarith
    exact (mul_pos_iff_of_pos_left hκ).mp (Real.sqrt_pos.mp hrt)
  · intro h
    have hrt : 0 < Real.sqrt (κ * effectiveLinearGrowth c p) :=
      Real.sqrt_pos.mpr (mul_pos hκ h)
    linarith

/-- **Quadratic dispersion threshold**: For `κ > 0`, `r_eff > 0`, and `speed > 0`, the dispersion
polynomial `κ λ² - c λ + r_eff = 0` admits a positive spatial decay rate `λ > 0` if and only if
`speed ≥ 2 √(κ r_eff)`. -/
theorem moment_char_poly_real_roots_iff {κ r_eff speed : ℝ}
    (hκ : 0 < κ) (hr : 0 < r_eff) (hspeed : 0 < speed) :
    (∃ lam > 0, κ * lam ^ 2 - speed * lam + r_eff = 0) ↔
      2 * Real.sqrt (κ * r_eff) ≤ speed := by
  have hκr : 0 ≤ κ * r_eff := (mul_pos hκ hr).le
  have hsq : Real.sqrt (κ * r_eff) ^ 2 = κ * r_eff := Real.sq_sqrt hκr
  have hrt : 0 ≤ Real.sqrt (κ * r_eff) := Real.sqrt_nonneg _
  constructor
  · rintro ⟨lam, -, hroot⟩
    have hid : (2 * κ * lam - speed) ^ 2 + 4 * (κ * r_eff) = speed ^ 2 := by
      nlinarith
    have hsq_le : (2 * Real.sqrt (κ * r_eff)) ^ 2 ≤ speed ^ 2 := by
      nlinarith [sq_nonneg (2 * κ * lam - speed)]
    nlinarith
  · intro hle
    have hΔ : 0 ≤ speed ^ 2 - 4 * κ * r_eff := by nlinarith
    refine ⟨(speed + Real.sqrt (speed ^ 2 - 4 * κ * r_eff)) / (2 * κ), ?_, ?_⟩
    · exact div_pos (by linarith [Real.sqrt_nonneg (speed ^ 2 - 4 * κ * r_eff)])
        (by linarith)
    · have hΔ_sq : Real.sqrt (speed ^ 2 - 4 * κ * r_eff) ^ 2 = speed ^ 2 - 4 * κ * r_eff :=
        Real.sq_sqrt hΔ
      have hnum : (speed + Real.sqrt (speed ^ 2 - 4 * κ * r_eff)) ^ 2 -
          2 * speed * (speed + Real.sqrt (speed ^ 2 - 4 * κ * r_eff)) + 4 * κ * r_eff = 0 := by
        linear_combination hΔ_sq
      have hκ_ne : κ ≠ 0 := hκ.ne'
      have h4 : speed ^ 2 - κ * 4 * r_eff = speed ^ 2 - 4 * κ * r_eff := by ring
      field_simp
      rw [h4]
      linear_combination hnum

/-- **Supplementary Section SM4 characteristic polynomial factorization**: The `(V, W)` block
of the `6 × 6` linearised moment Jacobian factors as
`(κ λ² + c λ - α)² - 2 β = (κ λ² + c λ - (α + √(2β))) (κ λ² + c λ - (α - √(2β)))`,
yielding the threshold `c_lin = 2 √(κ (√(2β) - α))` in Case 5. -/
theorem sm4_char_poly_factorization (p : CaseParams) (κ speed lam : ℝ) (hβ : 0 ≤ p.β) :
    (κ * lam ^ 2 + speed * lam - p.α) ^ 2 - 2 * p.β =
      (κ * lam ^ 2 + speed * lam - (p.α + Real.sqrt (2 * p.β))) *
        (κ * lam ^ 2 + speed * lam - (p.α - Real.sqrt (2 * p.β))) ∧
      cLin .case5 p κ = 2 * Real.sqrt (κ * (Real.sqrt (2 * p.β) - p.α)) := by
  refine ⟨?_, rfl⟩
  have hsq : Real.sqrt (2 * p.β) ^ 2 = 2 * p.β := Real.sq_sqrt (by linarith)
  calc
    (κ * lam ^ 2 + speed * lam - p.α) ^ 2 - 2 * p.β
        = (κ * lam ^ 2 + speed * lam - p.α) ^ 2 - Real.sqrt (2 * p.β) ^ 2 := by rw [hsq]
    _ = (κ * lam ^ 2 + speed * lam - (p.α + Real.sqrt (2 * p.β))) *
          (κ * lam ^ 2 + speed * lam - (p.α - Real.sqrt (2 * p.β))) := by ring

private lemma continuous_deathRate_zero (c : ModelCase) (p : CaseParams) :
    Continuous (fun s => deathRate c p s 0) := by
  cases c <;>
    simp only [deathRate_case1, deathRate_case1b, deathRate_case2,
      deathRate_case3, deathRate_case4, deathRate_case5] <;>
    fun_prop

private lemma continuous_divisionRate_zero (c : ModelCase) (p : CaseParams) :
    Continuous (fun s => divisionRate c p s 0) := by
  cases c <;>
    simp only [divisionRate_case1, divisionRate_case1b, divisionRate_case2,
      divisionRate_case3, divisionRate_case4, divisionRate_case5] <;>
    fun_prop

/-- **Separable travelling-wave reduction (Equations (5.4)–(5.7))**: For `φ(a, z) = A(a) e^{-λ z}`
with `A(0) = A₀ ≠ 0`, the exponential profile
`A(a) = A₀ exp(-∫₀^a (c λ - κ λ² + μ(s, 0) + β(s, 0)) ds)` solves the linearised PDE (5.4) and
age profile ODE (5.5), and satisfies the renewal boundary condition (5.6) if and only if
`satisfiesDispersion c p κ speed lam` holds. -/
theorem separable_wave_pde_iff (c : ModelCase) (p : CaseParams) (κ speed lam A₀ : ℝ)
    (hA₀ : A₀ ≠ 0) :
    let Λ := speed * lam - κ * lam ^ 2
    let A : ℝ → ℝ := fun a =>
      A₀ * Real.exp (-∫ s in (0 : ℝ)..a, (Λ + deathRate c p s 0 + divisionRate c p s 0))
    let φ : ℝ → ℝ → ℝ := fun a z => A a * Real.exp (-lam * z)
    (∀ a : ℝ, deriv A a + (Λ + deathRate c p a 0 + divisionRate c p a 0) * A a = 0) ∧
    (∀ a z : ℝ, -speed * (-lam * φ a z) + deriv (fun a' => φ a' z) a =
      κ * (lam ^ 2 * φ a z) - (deathRate c p a 0 + divisionRate c p a 0) * φ a z) ∧
    ((A 0 = 2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a 0 * A a) ↔
      satisfiesDispersion c p κ speed lam) := by
  intro Λ A φ
  let g : ℝ → ℝ := fun s => Λ + deathRate c p s 0 + divisionRate c p s 0
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_deathRate_zero c p)).add (continuous_divisionRate_zero c p)
  have hA_deriv : ∀ a : ℝ, HasDerivAt A (-g a * A a) a := by
    intro a
    have hint : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g a) a :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 a)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hexp : HasDerivAt (fun u => Real.exp (-∫ s in (0 : ℝ)..u, g s))
        (-g a * Real.exp (-∫ s in (0 : ℝ)..a, g s)) a := by
      simpa [mul_comm] using hint.neg.exp
    convert hexp.const_mul A₀ using 1
    dsimp only [A]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [(hA_deriv a).deriv]
    ring
  · intro a z
    have hφ_deriv : HasDerivAt (fun a' => φ a' z) (-g a * A a * Real.exp (-lam * z)) a :=
      (hA_deriv a).mul_const (Real.exp (-lam * z))
    rw [hφ_deriv.deriv]
    dsimp only [φ, g, Λ]
    ring
  · have hA0_eval : A 0 = A₀ := by simp [A]
    have hA_split : ∀ a : ℝ,
        A a = A₀ * Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a,
          (deathRate c p s 0 + divisionRate c p s 0)) := by
      intro a
      dsimp only [A]
      have h_int : (∫ s in (0 : ℝ)..a, (Λ + deathRate c p s 0 + divisionRate c p s 0)) =
          Λ * a + ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0) := by
        have h_assoc : (∫ s in (0 : ℝ)..a, (Λ + deathRate c p s 0 + divisionRate c p s 0)) =
            ∫ s in (0 : ℝ)..a, (Λ + (deathRate c p s 0 + divisionRate c p s 0)) := by
          congr 1; ext s; ring
        rw [h_assoc, intervalIntegral.integral_add
          (f := fun _ => Λ) (g := fun s => deathRate c p s 0 + divisionRate c p s 0)
          intervalIntegrable_const
          (((continuous_deathRate_zero c p).add
            (continuous_divisionRate_zero c p)).intervalIntegrable 0 a)]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm a Λ]
      rw [h_int]
      congr 2
      ring
    have hrhs : (2 * ∫ a in Ioi (0 : ℝ), divisionRate c p a 0 * A a) =
        A₀ * dispersionKernelIntegral c p Λ := by
      have h_integrand : (fun a => divisionRate c p a 0 * A a) =
          fun a => A₀ * (divisionRate c p a 0 *
            Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0))) := by
        ext a
        rw [hA_split a]
        ring
      rw [h_integrand, integral_const_mul, dispersionKernelIntegral_def]
      ring
    rw [hA0_eval, hrhs, satisfiesDispersion_def]
    constructor
    · intro h
      apply mul_left_cancel₀ hA₀
      linarith
    · intro h
      rw [h, mul_one]

/-- **Explicit dispersion relation for maturation-delay models (Equation (5.9), (SM4.7))**:
For Cases 4 and 5 with `α ≠ 0`, the dispersion relation `K(c λ - κ λ²) = 1` reduces to
`1 = 2 β ∫₀^∞ a e^{-α a} exp(-(c λ - κ λ²) a - (β / α²)(1 - e^{-α a}(1 + α a))) da`. -/
theorem dispersion_case5_explicit (c : ModelCase) (p : CaseParams) (κ speed lam : ℝ)
    (hc : c = .case4 ∨ c = .case5) (hα : p.α ≠ 0) :
    satisfiesDispersion c p κ speed lam ↔
      1 = 2 * p.β * ∫ a in Ioi (0 : ℝ), a * Real.exp (-p.α * a) *
        Real.exp (-(speed * lam - κ * lam ^ 2) * a -
          p.β / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a))) := by
  have hdeath : ∀ s : ℝ, deathRate c p s 0 = 0 := by
    intro s
    rcases hc with rfl | rfl <;> simp
  have hdiv : ∀ s : ℝ, divisionRate c p s 0 = p.β * s * Real.exp (-p.α * s) := by
    intro s
    rcases hc with rfl | rfl <;> simp
  have hinner : ∀ a : ℝ,
      (∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) =
        p.β / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a)) := by
    intro a
    let F : ℝ → ℝ := fun s => -(p.β / p.α ^ 2) * (Real.exp (-p.α * s) * (1 + p.α * s))
    have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) a,
        HasDerivAt F (deathRate c p s 0 + divisionRate c p s 0) s := by
      intro s _
      have hexp : HasDerivAt (fun t => Real.exp (-p.α * t)) (-p.α * Real.exp (-p.α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-p.α)).exp
      have hlin : HasDerivAt (fun t => 1 + p.α * t) p.α s := by
        simpa using ((hasDerivAt_id s).const_mul p.α).const_add 1
      have hprod : HasDerivAt (fun t => Real.exp (-p.α * t) * (1 + p.α * t))
          ((-p.α * Real.exp (-p.α * s)) * (1 + p.α * s) + Real.exp (-p.α * s) * p.α) s :=
        hexp.mul hlin
      convert hprod.const_mul (-(p.β / p.α ^ 2)) using 1
      rw [hdeath s, hdiv s, zero_add]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((continuous_deathRate_zero c p).add (continuous_divisionRate_zero c p)
        |>.intervalIntegrable 0 a)]
    dsimp only [F]
    simp only [mul_zero, Real.exp_zero, add_zero, mul_one]
    ring
  rw [satisfiesDispersion_def, dispersionKernelIntegral_def, eq_comm]
  have h_eq : (∫ a in Ioi (0 : ℝ), divisionRate c p a 0 *
      Real.exp (-(speed * lam - κ * lam ^ 2) * a -
        ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0))) =
      p.β * ∫ a in Ioi (0 : ℝ), a * Real.exp (-p.α * a) *
        Real.exp (-(speed * lam - κ * lam ^ 2) * a -
          p.β / p.α ^ 2 * (1 - Real.exp (-p.α * a) * (1 + p.α * a))) := by
    rw [← integral_const_mul]
    congr 1
    ext a
    rw [hdiv a, hinner a]
    ring
  rw [h_eq, ← mul_assoc]

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    (∫ a in Ioi (0 : ℝ), Real.exp (-r * a)) = 1 / r := by
  let g : ℝ → ℝ := fun a => -(1 / r) * Real.exp (-r * a)
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg_deriv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt g (Real.exp (-r * a)) a := by
    intro a _
    have hexp : HasDerivAt (fun t => Real.exp (-r * t)) (-r * Real.exp (-r * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-r)).exp
    convert hexp.const_mul (-(1 / r)) using 1
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
  have hg_nonneg : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-r * a) := fun a _ => Real.exp_nonneg _
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have ht : Tendsto (fun a => -r * a) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
    simpa [g] using (Real.tendsto_exp_atBot.comp ht).const_mul (-(1 / r))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hg_cont.continuousWithinAt hg_deriv
    hg_nonneg hg_tend]
  simp [g]

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun a => Real.exp (-r * a)) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0

private lemma mul_exp_neg_le_two_div {r a : ℝ} (hr : 0 < r) :
    a * Real.exp (-r * a) ≤ (2 / r) * Real.exp (-(r / 2) * a) := by
  have hbound : (r / 2) * a ≤ Real.exp ((r / 2) * a) :=
    le_trans (by linarith) (add_one_le_exp ((r / 2) * a))
  have hexp : Real.exp (-r * a) = Real.exp (-(r / 2) * a) * Real.exp (-(r / 2) * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp ((r / 2) * a) * Real.exp (-(r / 2) * a) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    a * Real.exp (-r * a)
        = (2 / r) * (((r / 2) * a) * Real.exp (-(r / 2) * a)) * Real.exp (-(r / 2) * a) := by
          have hr_ne : r ≠ 0 := hr.ne'
          rw [hexp]; field_simp
    _ ≤ (2 / r) * (Real.exp ((r / 2) * a) * Real.exp (-(r / 2) * a)) *
          Real.exp (-(r / 2) * a) := by
          gcongr
    _ = (2 / r) * Real.exp (-(r / 2) * a) := by rw [hcancel]; ring

private lemma integral_Ioi_mul_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    (∫ a in Ioi (0 : ℝ), a * Real.exp (-r * a)) = 1 / r ^ 2 := by
  let g : ℝ → ℝ := fun a => -(1 / r ^ 2) * (Real.exp (-r * a) * (1 + r * a))
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt g (a * Real.exp (-r * a)) a := by
    intro a _
    have hexp : HasDerivAt (fun t => Real.exp (-r * t)) (-r * Real.exp (-r * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-r)).exp
    have hlin : HasDerivAt (fun t => 1 + r * t) r a := by
      simpa using ((hasDerivAt_id a).const_mul r).const_add 1
    have hprod : HasDerivAt (fun t => Real.exp (-r * t) * (1 + r * t))
        ((-r * Real.exp (-r * a)) * (1 + r * a) + Real.exp (-r * a) * r) a :=
      hexp.mul hlin
    refine (hprod.const_mul (-(1 / r ^ 2))).congr_deriv ?_
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring
  have hg_nonneg : ∀ a ∈ Ioi (0 : ℝ), 0 ≤ a * Real.exp (-r * a) :=
    fun a ha => mul_nonneg ha.out.le (Real.exp_nonneg _)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have h2 : Tendsto (fun a => Real.exp (-r * a)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id)
    have h_half : Tendsto (fun a => (2 / r) * Real.exp (-(r / 2) * a)) atTop (𝓝 0) := by
      have ht : Tendsto (fun a => -(r / 2) * a) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hr)) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 / r)
    have h1 : Tendsto (fun a => a * Real.exp (-r * a)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_half
        (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ha => mul_nonneg ha (Real.exp_nonneg _))
        (Eventually.of_forall fun _ => mul_exp_neg_le_two_div hr)
    have h_lim : Tendsto
        (fun a => -(1 / r ^ 2) * Real.exp (-r * a) - (1 / r) * (a * Real.exp (-r * a)))
        atTop (𝓝 0) := by
      have hsub := (h2.const_mul (-(1 / r ^ 2))).sub (h1.const_mul (1 / r))
      simp only [mul_zero, sub_self] at hsub
      exact hsub
    refine h_lim.congr fun a => ?_
    dsimp only [g]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hg_cont.continuousWithinAt hg_deriv
    hg_nonneg hg_tend]
  simp [g]

private lemma integrableOn_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun a => a * Real.exp (-r * a)) (Ioi 0) := by
  have h1 : IntegrableOn (fun a => (2 / r) * Real.exp (-(r / 2) * a)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (half_pos hr)).const_mul (2 / r)
  refine h1.mono' (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun _ ha => ?_
  rw [Real.norm_of_nonneg (mul_nonneg ha.out.le (Real.exp_nonneg _))]
  exact mul_exp_neg_le_two_div hr

private lemma dispersion_const_rate_iff {β₀ μ₀ Λ : ℝ} (hβ : 0 < β₀) :
    (2 * ∫ a in Ioi (0 : ℝ), β₀ * Real.exp (-Λ * a - ∫ _ in (0 : ℝ)..a, (μ₀ + β₀))) = 1 ↔
      Λ = β₀ - μ₀ := by
  have hint_const : ∀ a : ℝ, (∫ _ in (0 : ℝ)..a, (μ₀ + β₀)) = a * (μ₀ + β₀) := by
    intro a; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h_eq : (2 * ∫ a in Ioi (0 : ℝ), β₀ * Real.exp (-Λ * a - ∫ _ in (0 : ℝ)..a, (μ₀ + β₀))) =
      2 * β₀ * ∫ a in Ioi (0 : ℝ), Real.exp (-(Λ + μ₀ + β₀) * a) := by
    rw [integral_const_mul]
    have hfn : (fun a => Real.exp (-Λ * a - ∫ _ in (0 : ℝ)..a, (μ₀ + β₀))) =
        fun a => Real.exp (-(Λ + μ₀ + β₀) * a) := by
      ext a
      rw [hint_const a]
      exact congrArg Real.exp (by ring)
    rw [hfn]
    ring
  rw [h_eq]
  by_cases hr : 0 < Λ + μ₀ + β₀
  · rw [integral_Ioi_exp_neg_mul hr]
    have hr_ne : Λ + μ₀ + β₀ ≠ 0 := hr.ne'
    constructor
    · intro h
      have hmul : 2 * β₀ = Λ + μ₀ + β₀ := by
        have := congrArg (· * (Λ + μ₀ + β₀)) h
        field_simp at this
        linarith
      linarith
    · intro hΛ
      rw [hΛ]
      have hsum : β₀ - μ₀ + μ₀ + β₀ = 2 * β₀ := by ring
      rw [hsum]
      field_simp
  · push Not at hr
    have h_not_int : ¬ IntegrableOn (fun a => Real.exp (-(Λ + μ₀ + β₀) * a)) (Ioi 0) := by
      intro hint
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
        refine hint.mono' aestronglyMeasurable_const ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
        rw [Real.norm_of_nonneg zero_le_one]
        exact Real.one_le_exp (by nlinarith [ha.out])
      obtain ⟨n, hn⟩ := exists_nat_gt (∫ _ in Ioi (0 : ℝ), (1 : ℝ))
      have hle : (n : ℝ) ≤ ∫ _ in Ioi (0 : ℝ), (1 : ℝ) := by
        have hIoc : (∫ _ in Ioc (0 : ℝ) (n : ℝ), (1 : ℝ)) = (n : ℝ) := by simp
        rw [← hIoc]
        exact setIntegral_mono_set hconst (ae_of_all _ fun _ => zero_le_one)
          (Ioc_subset_Ioi_self.eventuallySubset)
      linarith
    rw [integral_undef h_not_int]
    constructor
    · intro h; norm_num at h
    · intro hΛ; linarith

/-- **Exact minimal wave speed in Case 1 (Equation (5.11))**: For age-independent rates
`μ(a, P) = μ` and `β(a, P) = β(1 - P)` with `β > μ > 0`, `c_min = c_lin = 2 √(κ (β - μ))`. -/
theorem cmin_eq_clin_case1 (p : CaseParams) (κ : ℝ)
    (hκ : 0 < κ) (hμ : 0 < p.μ) (hβ : p.μ < p.β) :
    minimalWaveSpeed .case1 p κ = cLin .case1 p κ := by
  have hβ_pos : 0 < p.β := by linarith
  have hr_pos : 0 < p.β - p.μ := sub_pos.mpr hβ
  have hclin_pos : 0 < cLin .case1 p κ :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hκ hr_pos))
  have hset : {speed : ℝ | 0 < speed ∧ ∃ lam > 0, satisfiesDispersion .case1 p κ speed lam} =
      Ici (cLin .case1 p κ) := by
    ext speed
    simp only [mem_ofPred_eq, mem_Ici, satisfiesDispersion_def, dispersionKernelIntegral_def,
      deathRate_case1, divisionRate_case1, sub_zero, mul_one]
    constructor
    · rintro ⟨hsp, lam, hlam, hdisp⟩
      rw [dispersion_const_rate_iff hβ_pos] at hdisp
      have hroot : κ * lam ^ 2 - speed * lam + (p.β - p.μ) = 0 := by linarith
      rw [cLin_def, effectiveLinearGrowth_case1]
      exact (moment_char_poly_real_roots_iff hκ hr_pos hsp).mp ⟨lam, hlam, hroot⟩
    · intro hle
      have hsp : 0 < speed := lt_of_lt_of_le hclin_pos hle
      rw [cLin_def, effectiveLinearGrowth_case1] at hle
      obtain ⟨lam, hlam, hroot⟩ := (moment_char_poly_real_roots_iff hκ hr_pos hsp).mpr hle
      refine ⟨hsp, lam, hlam, ?_⟩
      rw [dispersion_const_rate_iff hβ_pos]
      linarith
  rw [minimalWaveSpeed_def, hset, csInf_Ici]

/-- **Exact minimal wave speed in Case 1b (Equation (5.13))**: For density-dependent death
`μ(a, P) = μ P` and age-independent division `β(a, P) = β(1 - P)` with `β > 0`,
`c_min = c_lin = 2 √(κ β)`. -/
theorem cmin_eq_clin_case1b (p : CaseParams) (κ : ℝ) (hκ : 0 < κ) (hβ : 0 < p.β) :
    minimalWaveSpeed .case1b p κ = cLin .case1b p κ := by
  have hclin_pos : 0 < cLin .case1b p κ :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hκ hβ))
  have hset : {speed : ℝ | 0 < speed ∧ ∃ lam > 0, satisfiesDispersion .case1b p κ speed lam} =
      Ici (cLin .case1b p κ) := by
    ext speed
    simp only [mem_ofPred_eq, mem_Ici, satisfiesDispersion_def, dispersionKernelIntegral_def,
      deathRate_case1b, divisionRate_case1b, mul_zero, sub_zero, mul_one]
    constructor
    · rintro ⟨hsp, lam, hlam, hdisp⟩
      rw [dispersion_const_rate_iff hβ] at hdisp
      have hroot : κ * lam ^ 2 - speed * lam + p.β = 0 := by linarith
      rw [cLin_def, effectiveLinearGrowth_case1b]
      exact (moment_char_poly_real_roots_iff hκ hβ hsp).mp ⟨lam, hlam, hroot⟩
    · intro hle
      have hsp : 0 < speed := lt_of_lt_of_le hclin_pos hle
      rw [cLin_def, effectiveLinearGrowth_case1b] at hle
      obtain ⟨lam, hlam, hroot⟩ := (moment_char_poly_real_roots_iff hκ hβ hsp).mpr hle
      refine ⟨hsp, lam, hlam, ?_⟩
      rw [dispersion_const_rate_iff hβ]
      linarith
  rw [minimalWaveSpeed_def, hset, csInf_Ici]

private lemma setIntegral_Ioi_lt_of_lt {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ a ∈ Ioi (0 : ℝ), f a < g a) :
    (∫ a in Ioi (0 : ℝ), f a) < ∫ a in Ioi (0 : ℝ), g a := by
  rw [← sub_pos, ← integral_sub hg hf]
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => sub_nonneg.mpr (hlt a ha).le)
    (hg.sub hf)]
  have hsupp : (Function.support fun a => g a - f a) ∩ Ioi (0 : ℝ) = Ioi 0 := by
    ext a
    simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro ha
    exact sub_ne_zero.mpr (hlt a ha).ne'
  rw [hsupp]
  simp

private noncomputable def kernelIntegrand (c : ModelCase) (p : CaseParams) (Λ a : ℝ) : ℝ :=
  divisionRate c p a 0 *
    Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0))

private lemma continuous_kernelIntegrand (c : ModelCase) (p : CaseParams) (Λ : ℝ) :
    Continuous (kernelIntegrand c p Λ) := by
  let g : ℝ → ℝ := fun s => deathRate c p s 0 + divisionRate c p s 0
  have hg : Continuous g := (continuous_deathRate_zero c p).add (continuous_divisionRate_zero c p)
  have hint_cont : Continuous (fun a => ∫ s in (0 : ℝ)..a, g s) := by
    refine Differentiable.continuous (𝕜 := ℝ) fun a => ?_
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 a)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).differentiableAt
  have hlin : Continuous (fun a : ℝ => -Λ * a) := continuous_const.mul (continuous_id (X := ℝ))
  exact (continuous_divisionRate_zero c p).mul
    (Real.continuous_exp.comp (hlin.sub hint_cont))

private lemma age_dependent_kernel_integrableOn {c : ModelCase} {p : CaseParams} {Λ : ℝ}
    (hc : c = .case2 ∨ c = .case3 ∨ c = .case4 ∨ c = .case5)
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) (hΛ : 0 ≤ Λ) :
    IntegrableOn (kernelIntegrand c p Λ) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun a => p.β * Real.exp (-p.α * a) + p.β * (a * Real.exp (-p.α * a))) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi hα).const_mul p.β).add
      ((integrableOn_mul_exp_neg_mul_Ioi hα).const_mul p.β)
  refine hdom.mono' (continuous_kernelIntegrand c p Λ).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
  have ha0 : 0 ≤ a := ha.out.le
  have hdiv_nn : 0 ≤ divisionRate c p a 0 := by
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
        sub_zero, mul_one] <;>
      positivity
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0) := by
    refine intervalIntegral.integral_nonneg ha0 fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [deathRate_case2, deathRate_case3, deathRate_case4, deathRate_case5,
        divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
        mul_zero, sub_zero, mul_one, zero_add] <;>
      positivity
  have hexp_le : Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) ≤
      1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [kernelIntegrand, Real.norm_of_nonneg (mul_nonneg hdiv_nn (Real.exp_nonneg _))]
  have h1 : divisionRate c p a 0 *
      Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) ≤
      divisionRate c p a 0 := mul_le_of_le_one_right hdiv_nn hexp_le
  have h2 : divisionRate c p a 0 ≤
      p.β * Real.exp (-p.α * a) + p.β * (a * Real.exp (-p.α * a)) := by
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [divisionRate_case2, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (mul_nonneg ha0 (Real.exp_nonneg (-p.α * a)))]
    · simp only [divisionRate_case3, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (Real.exp_nonneg (-p.α * a))]
    · simp only [divisionRate_case4, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (Real.exp_nonneg (-p.α * a))]
    · simp only [divisionRate_case5, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (Real.exp_nonneg (-p.α * a))]
  exact h1.trans h2

private lemma age_dependent_kernel_strictAntiOn {c : ModelCase} {p : CaseParams}
    (hc : c = .case2 ∨ c = .case3 ∨ c = .case4 ∨ c = .case5)
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) :
    StrictAntiOn (dispersionKernelIntegral c p) (Ici 0) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt
  simp only [dispersionKernelIntegral_def]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  refine setIntegral_Ioi_lt_of_lt
    (age_dependent_kernel_integrableOn hc hβ hμ hα hΛ₂)
    (age_dependent_kernel_integrableOn hc hβ hμ hα hΛ₁) ?_
  intro a ha
  have ha_pos : 0 < a := ha.out
  have hdiv_pos : 0 < divisionRate c p a 0 := by
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
        sub_zero, mul_one] <;>
      positivity
  apply mul_lt_mul_of_pos_left _ hdiv_pos
  exact Real.exp_lt_exp.mpr (by nlinarith)

private lemma age_dependent_kernel_continuousOn {c : ModelCase} {p : CaseParams}
    (hc : c = .case2 ∨ c = .case3 ∨ c = .case4 ∨ c = .case5)
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) :
    ContinuousOn (dispersionKernelIntegral c p) (Ici 0) := by
  unfold dispersionKernelIntegral
  refine ContinuousOn.const_mul ?_ 2
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun a => p.β * Real.exp (-p.α * a) + p.β * (a * Real.exp (-p.α * a)))
    (fun Λ _ => (continuous_kernelIntegrand c p Λ).aestronglyMeasurable) ?_
    (((integrableOn_exp_neg_mul_Ioi hα).const_mul p.β).add
      ((integrableOn_mul_exp_neg_mul_Ioi hα).const_mul p.β))
    (ae_of_all _ fun a => Continuous.continuousOn (by
      have hint_cont : Continuous (fun Λ : ℝ =>
          -Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) :=
        (((continuous_id (X := ℝ)).neg.mul continuous_const).sub continuous_const)
      exact continuous_const.mul (Real.continuous_exp.comp hint_cont)))
  intro Λ hΛ
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
  have ha0 : 0 ≤ a := ha.out.le
  have hdiv_nn : 0 ≤ divisionRate c p a 0 := by
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
        sub_zero, mul_one] <;>
      positivity
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0) := by
    refine intervalIntegral.integral_nonneg ha0 fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [deathRate_case2, deathRate_case3, deathRate_case4, deathRate_case5,
        divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
        mul_zero, sub_zero, mul_one, zero_add] <;>
      positivity
  have hexp_le : Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) ≤
      1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hΛ])
  rw [Real.norm_of_nonneg (mul_nonneg hdiv_nn (Real.exp_nonneg _))]
  have h1 : divisionRate c p a 0 *
      Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0)) ≤
      divisionRate c p a 0 := mul_le_of_le_one_right hdiv_nn hexp_le
  have h2 : divisionRate c p a 0 ≤
      p.β * Real.exp (-p.α * a) + p.β * (a * Real.exp (-p.α * a)) := by
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [divisionRate_case2, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (mul_nonneg ha0 (Real.exp_nonneg (-p.α * a)))]
    · simp only [divisionRate_case3, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (Real.exp_nonneg (-p.α * a))]
    · simp only [divisionRate_case4, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (Real.exp_nonneg (-p.α * a))]
    · simp only [divisionRate_case5, sub_zero, mul_one]
      linarith [mul_nonneg hβ.le (Real.exp_nonneg (-p.α * a))]
  exact h1.trans h2

private lemma age_dependent_kernel_strict_upper_bound {c : ModelCase} {p : CaseParams} {Λ : ℝ}
    (hc : c = .case2 ∨ c = .case3 ∨ c = .case4 ∨ c = .case5)
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) (hΛ : 0 ≤ Λ) :
    dispersionKernelIntegral c p Λ <
      match c with
      | .case2 => 2 * p.β / (Λ + p.μ + p.α)
      | .case3 => 2 * p.β / (Λ + p.μ + p.α) ^ 2
      | .case4 | .case5 => 2 * p.β / (Λ + p.α) ^ 2
      | .case1 | .case1b => 0 := by
  have hint_pos : ∀ a ∈ Ioi (0 : ℝ),
      0 < ∫ s in (0 : ℝ)..a, divisionRate c p s 0 := by
    intro a ha
    have ha_pos : 0 < a := ha.out
    have hcont : Continuous (fun s => divisionRate c p s 0) := continuous_divisionRate_zero c p
    refine intervalIntegral.integral_pos ha_pos hcont.continuousOn (fun s hs => ?_)
      ⟨a / 2, ⟨(half_pos ha_pos).le, (half_lt_self ha_pos).le⟩, ?_⟩
    · have hs0 : 0 ≤ s := hs.1.le
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp only [divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
          sub_zero, mul_one] <;>
        positivity
    · rcases hc with rfl | rfl | rfl | rfl <;>
        simp only [divisionRate_case2, divisionRate_case3, divisionRate_case4, divisionRate_case5,
          sub_zero, mul_one] <;>
        positivity
  rcases hc with rfl | rfl | rfl | rfl
  · have hr : 0 < Λ + p.μ + p.α := by linarith
    have hint_eq : (2 * p.β / (Λ + p.μ + p.α)) =
        2 * ∫ a in Ioi (0 : ℝ), p.β * Real.exp (-(Λ + p.μ + p.α) * a) := by
      rw [integral_const_mul, integral_Ioi_exp_neg_mul hr]
      ring
    rw [dispersionKernelIntegral_def, hint_eq]
    apply mul_lt_mul_of_pos_left _ zero_lt_two
    refine setIntegral_Ioi_lt_of_lt
      (age_dependent_kernel_integrableOn (Or.inl rfl) hβ hμ hα hΛ)
      ((integrableOn_exp_neg_mul_Ioi hr).const_mul p.β) ?_
    intro a ha
    have h_int_a : (∫ s in (0 : ℝ)..a, (deathRate .case2 p s 0 + divisionRate .case2 p s 0)) =
        p.μ * a + ∫ s in (0 : ℝ)..a, divisionRate .case2 p s 0 := by
      rw [intervalIntegral.integral_add
        (f := fun s => deathRate .case2 p s 0) (g := fun s => divisionRate .case2 p s 0)
        ((continuous_deathRate_zero .case2 p).intervalIntegrable 0 a)
        ((continuous_divisionRate_zero .case2 p).intervalIntegrable 0 a)]
      simp only [deathRate_case2, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_comm a p.μ]
    rw [divisionRate_case2, sub_zero, mul_one, h_int_a, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hβ
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith [hint_pos a ha])
  · have hr : 0 < Λ + p.μ + p.α := by linarith
    have hint_eq : (2 * p.β / (Λ + p.μ + p.α) ^ 2) =
        2 * ∫ a in Ioi (0 : ℝ), p.β * (a * Real.exp (-(Λ + p.μ + p.α) * a)) := by
      rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul hr]
      ring
    rw [dispersionKernelIntegral_def, hint_eq]
    apply mul_lt_mul_of_pos_left _ zero_lt_two
    refine setIntegral_Ioi_lt_of_lt
      (age_dependent_kernel_integrableOn (Or.inr (Or.inl rfl)) hβ hμ hα hΛ)
      ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul p.β) ?_
    intro a ha
    have h_int_a : (∫ s in (0 : ℝ)..a, (deathRate .case3 p s 0 + divisionRate .case3 p s 0)) =
        p.μ * a + ∫ s in (0 : ℝ)..a, divisionRate .case3 p s 0 := by
      rw [intervalIntegral.integral_add
        (f := fun s => deathRate .case3 p s 0) (g := fun s => divisionRate .case3 p s 0)
        ((continuous_deathRate_zero .case3 p).intervalIntegrable 0 a)
        ((continuous_divisionRate_zero .case3 p).intervalIntegrable 0 a)]
      simp only [deathRate_case3, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_comm a p.μ]
    rw [divisionRate_case3, sub_zero, mul_one, h_int_a]
    have hcoeff : 0 < p.β * a := mul_pos hβ ha.out
    calc
      p.β * a * Real.exp (-p.α * a) *
          Real.exp (-Λ * a - (p.μ * a + ∫ s in (0 : ℝ)..a, divisionRate .case3 p s 0))
          = (p.β * a) * (Real.exp (-p.α * a) *
              Real.exp (-Λ * a - (p.μ * a + ∫ s in (0 : ℝ)..a, divisionRate .case3 p s 0))) := by
            ring
      _ < (p.β * a) * Real.exp (-(Λ + p.μ + p.α) * a) := by
            apply mul_lt_mul_of_pos_left _ hcoeff
            rw [← Real.exp_add]
            exact Real.exp_lt_exp.mpr (by linarith [hint_pos a ha])
      _ = p.β * (a * Real.exp (-(Λ + p.μ + p.α) * a)) := by ring
  · have hr : 0 < Λ + p.α := by linarith
    have hint_eq : (2 * p.β / (Λ + p.α) ^ 2) =
        2 * ∫ a in Ioi (0 : ℝ), p.β * (a * Real.exp (-(Λ + p.α) * a)) := by
      rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul hr]
      ring
    rw [dispersionKernelIntegral_def, hint_eq]
    apply mul_lt_mul_of_pos_left _ zero_lt_two
    refine setIntegral_Ioi_lt_of_lt
      (age_dependent_kernel_integrableOn (Or.inr (Or.inr (Or.inl rfl))) hβ hμ hα hΛ)
      ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul p.β) ?_
    intro a ha
    have h_int_a : (∫ s in (0 : ℝ)..a, (deathRate .case4 p s 0 + divisionRate .case4 p s 0)) =
        ∫ s in (0 : ℝ)..a, divisionRate .case4 p s 0 := by
      simp only [deathRate_case4, mul_zero, zero_add]
    rw [divisionRate_case4, sub_zero, mul_one, h_int_a]
    have hcoeff : 0 < p.β * a := mul_pos hβ ha.out
    calc
      p.β * a * Real.exp (-p.α * a) *
          Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, divisionRate .case4 p s 0)
          = (p.β * a) * (Real.exp (-p.α * a) *
              Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, divisionRate .case4 p s 0)) := by ring
      _ < (p.β * a) * Real.exp (-(Λ + p.α) * a) := by
            apply mul_lt_mul_of_pos_left _ hcoeff
            rw [← Real.exp_add]
            exact Real.exp_lt_exp.mpr (by linarith [hint_pos a ha])
      _ = p.β * (a * Real.exp (-(Λ + p.α) * a)) := by ring
  · have hr : 0 < Λ + p.α := by linarith
    have hint_eq : (2 * p.β / (Λ + p.α) ^ 2) =
        2 * ∫ a in Ioi (0 : ℝ), p.β * (a * Real.exp (-(Λ + p.α) * a)) := by
      rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul hr]
      ring
    rw [dispersionKernelIntegral_def, hint_eq]
    apply mul_lt_mul_of_pos_left _ zero_lt_two
    refine setIntegral_Ioi_lt_of_lt
      (age_dependent_kernel_integrableOn (Or.inr (Or.inr (Or.inr rfl))) hβ hμ hα hΛ)
      ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul p.β) ?_
    intro a ha
    have h_int_a : (∫ s in (0 : ℝ)..a, (deathRate .case5 p s 0 + divisionRate .case5 p s 0)) =
        ∫ s in (0 : ℝ)..a, divisionRate .case5 p s 0 := by
      simp only [deathRate_case5, mul_zero, zero_add]
    rw [divisionRate_case5, sub_zero, mul_one, h_int_a]
    have hcoeff : 0 < p.β * a := mul_pos hβ ha.out
    calc
      p.β * a * Real.exp (-p.α * a) *
          Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, divisionRate .case5 p s 0)
          = (p.β * a) * (Real.exp (-p.α * a) *
              Real.exp (-Λ * a - ∫ s in (0 : ℝ)..a, divisionRate .case5 p s 0)) := by ring
      _ < (p.β * a) * Real.exp (-(Λ + p.α) * a) := by
            apply mul_lt_mul_of_pos_left _ hcoeff
            rw [← Real.exp_add]
            exact Real.exp_lt_exp.mpr (by linarith [hint_pos a ha])
      _ = p.β * (a * Real.exp (-(Λ + p.α) * a)) := by ring

private lemma age_dependent_root_lt_r_eff {c : ModelCase} {p : CaseParams} {Λ : ℝ}
    (hc : c = .case2 ∨ c = .case3 ∨ c = .case4 ∨ c = .case5)
    (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α) (hΛ : 0 ≤ Λ)
    (hdisp : dispersionKernelIntegral c p Λ = 1) :
    Λ < effectiveLinearGrowth c p := by
  have hub := age_dependent_kernel_strict_upper_bound hc hβ hμ hα hΛ
  rw [hdisp] at hub
  rcases hc with rfl | rfl | rfl | rfl
  · simp only [effectiveLinearGrowth_case2]
    have hr : 0 < Λ + p.μ + p.α := by linarith
    have h1 := (lt_div_iff₀ hr).mp hub
    linarith
  · simp only [effectiveLinearGrowth_case3]
    have hr : 0 < Λ + p.μ + p.α := by linarith
    have h1 := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hub
    have hsq : Real.sqrt (2 * p.β) ^ 2 = 2 * p.β := Real.sq_sqrt (by linarith)
    have hrt : 0 ≤ Real.sqrt (2 * p.β) := Real.sqrt_nonneg _
    nlinarith
  · simp only [effectiveLinearGrowth_case4]
    have hr : 0 < Λ + p.α := by linarith
    have h1 := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hub
    have hsq : Real.sqrt (2 * p.β) ^ 2 = 2 * p.β := Real.sq_sqrt (by linarith)
    have hrt : 0 ≤ Real.sqrt (2 * p.β) := Real.sqrt_nonneg _
    nlinarith
  · simp only [effectiveLinearGrowth_case5]
    have hr : 0 < Λ + p.α := by linarith
    have h1 := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hub
    have hsq : Real.sqrt (2 * p.β) ^ 2 = 2 * p.β := Real.sq_sqrt (by linarith)
    have hrt : 0 ≤ Real.sqrt (2 * p.β) := Real.sqrt_nonneg _
    nlinarith

/-- **Age-structured wave-speed slowing (Section 5.3 & Table 5)**: For age-dependent Cases 2–5
under positive parameters and supercritical low-density renewal (`K(0) > 1`), there is a unique
`Λ_* > 0` solving `K(Λ_*) = 1`, the exact minimal wave speed is `c_min = 2 √(κ Λ_*)`, and
`c_min < c_lin` strictly. -/
theorem cmin_lt_clin_age_dependent (c : ModelCase) (p : CaseParams) (κ : ℝ)
    (hc : c = .case2 ∨ c = .case3 ∨ c = .case4 ∨ c = .case5)
    (hκ : 0 < κ) (hβ : 0 < p.β) (hμ : 0 < p.μ) (hα : 0 < p.α)
    (hR0 : 1 < dispersionKernelIntegral c p 0) :
    (∃! Λ_star : ℝ, 0 < Λ_star ∧ dispersionKernelIntegral c p Λ_star = 1) ∧
    (∀ Λ_star : ℝ, 0 < Λ_star → dispersionKernelIntegral c p Λ_star = 1 →
      minimalWaveSpeed c p κ = 2 * Real.sqrt (κ * Λ_star)) ∧
    minimalWaveSpeed c p κ < cLin c p κ := by
  have hanti := age_dependent_kernel_strictAntiOn hc hβ hμ hα
  have hcont := age_dependent_kernel_continuousOn hc hβ hμ hα
  let Λ_hi : ℝ := max 1 (4 * p.β)
  have hΛ_hi_ge1 : 1 ≤ Λ_hi := le_max_left _ _
  have hΛ_hi_ge4β : 4 * p.β ≤ Λ_hi := le_max_right _ _
  have hΛ_hi_pos : 0 < Λ_hi := lt_of_lt_of_le zero_lt_one hΛ_hi_ge1
  have hK_hi : dispersionKernelIntegral c p Λ_hi < 1 := by
    have hub := age_dependent_kernel_strict_upper_bound hc hβ hμ hα hΛ_hi_pos.le
    rcases hc with rfl | rfl | rfl | rfl
    · have hden : 4 * p.β ≤ Λ_hi + p.μ + p.α := by linarith
      have hdiv : 2 * p.β / (Λ_hi + p.μ + p.α) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]
        linarith
      linarith
    · have hden : 4 * p.β ≤ (Λ_hi + p.μ + p.α) ^ 2 := by nlinarith
      have hdiv : 2 * p.β / (Λ_hi + p.μ + p.α) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      linarith
    · have hden : 4 * p.β ≤ (Λ_hi + p.α) ^ 2 := by nlinarith
      have hdiv : 2 * p.β / (Λ_hi + p.α) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      linarith
    · have hden : 4 * p.β ≤ (Λ_hi + p.α) ^ 2 := by nlinarith
      have hdiv : 2 * p.β / (Λ_hi + p.α) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      linarith
  obtain ⟨Λ_star, hΛ_mem, hK_star⟩ :=
    intermediate_value_Icc' hΛ_hi_pos.le (hcont.mono Icc_subset_Ici_self)
      ⟨hK_hi.le, hR0.le⟩
  have hΛ_star_pos : 0 < Λ_star := by
    refine lt_of_le_of_ne hΛ_mem.1 ?_
    intro h0
    rw [h0, hK_star] at hR0
    exact lt_irrefl 1 hR0
  have huniq : ∀ Λ : ℝ, 0 < Λ → dispersionKernelIntegral c p Λ = 1 → Λ = Λ_star := by
    intro Λ hΛ hK
    rcases lt_trichotomy Λ Λ_star with hlt | rfl | hgt
    · have := hanti hΛ.le hΛ_star_pos.le hlt
      linarith
    · rfl
    · have := hanti hΛ_star_pos.le hΛ.le hgt
      linarith
  have hno_neg : ∀ Λ : ℝ, Λ < 0 → dispersionKernelIntegral c p Λ ≠ 1 := by
    intro Λ hΛ hK
    by_cases hint : IntegrableOn (kernelIntegrand c p Λ) (Ioi 0)
    · have hgt : dispersionKernelIntegral c p 0 < dispersionKernelIntegral c p Λ := by
        simp only [dispersionKernelIntegral_def]
        apply mul_lt_mul_of_pos_left _ zero_lt_two
        refine setIntegral_Ioi_lt_of_lt
          (age_dependent_kernel_integrableOn hc hβ hμ hα le_rfl) hint ?_
        intro a ha
        have ha_pos : 0 < a := ha.out
        have hdiv_pos : 0 < divisionRate c p a 0 := by
          rcases hc with rfl | rfl | rfl | rfl <;>
            simp only [divisionRate_case2, divisionRate_case3, divisionRate_case4,
              divisionRate_case5, sub_zero, mul_one] <;>
            positivity
        apply mul_lt_mul_of_pos_left _ hdiv_pos
        exact Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    · simp only [dispersionKernelIntegral_def] at hK
      have hint' : ¬ IntegrableOn
          (fun a => divisionRate c p a 0 * Real.exp (-Λ * a -
            ∫ s in (0 : ℝ)..a, (deathRate c p s 0 + divisionRate c p s 0))) (Ioi 0) := hint
      rw [integral_undef hint', mul_zero] at hK
      norm_num at hK
  have hcmin_formula : ∀ Λ₀ : ℝ, 0 < Λ₀ → dispersionKernelIntegral c p Λ₀ = 1 →
      minimalWaveSpeed c p κ = 2 * Real.sqrt (κ * Λ₀) := by
    intro Λ₀ hΛ₀ hK₀
    have hc₀_pos : 0 < 2 * Real.sqrt (κ * Λ₀) :=
      mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hκ hΛ₀))
    have hset : {speed : ℝ | 0 < speed ∧ ∃ lam > 0, satisfiesDispersion c p κ speed lam} =
        Ici (2 * Real.sqrt (κ * Λ₀)) := by
      ext speed
      simp only [mem_ofPred_eq, mem_Ici, satisfiesDispersion_def]
      constructor
      · rintro ⟨hsp, lam, hlam, hdisp⟩
        have hΛ_nn : 0 ≤ speed * lam - κ * lam ^ 2 := by
          by_contra hlt
          push Not at hlt
          exact hno_neg _ hlt hdisp
        have hΛ_eq : speed * lam - κ * lam ^ 2 = Λ₀ := by
          have hΛ_pos : 0 < speed * lam - κ * lam ^ 2 := by
            refine lt_of_le_of_ne hΛ_nn ?_
            intro h0
            rw [← h0] at hdisp
            linarith
          exact (huniq _ hΛ_pos hdisp).trans (huniq Λ₀ hΛ₀ hK₀).symm
        have hroot : κ * lam ^ 2 - speed * lam + Λ₀ = 0 := by linarith
        exact (moment_char_poly_real_roots_iff hκ hΛ₀ hsp).mp ⟨lam, hlam, hroot⟩
      · intro hle
        have hsp : 0 < speed := lt_of_lt_of_le hc₀_pos hle
        obtain ⟨lam, hlam, hroot⟩ := (moment_char_poly_real_roots_iff hκ hΛ₀ hsp).mpr hle
        refine ⟨hsp, lam, hlam, ?_⟩
        have hΛ_eq : speed * lam - κ * lam ^ 2 = Λ₀ := by linarith
        rw [hΛ_eq, hK₀]
    rw [minimalWaveSpeed_def, hset, csInf_Ici]
  refine ⟨⟨Λ_star, ⟨hΛ_star_pos, hK_star⟩, fun Λ h => huniq Λ h.1 h.2⟩, hcmin_formula, ?_⟩
  rw [hcmin_formula Λ_star hΛ_star_pos hK_star, cLin_def]
  have hr_gt := age_dependent_root_lt_r_eff hc hβ hμ hα hΛ_star_pos.le hK_star
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  exact Real.sqrt_lt_sqrt (mul_pos hκ hΛ_star_pos).le (mul_lt_mul_of_pos_left hr_gt hκ)

end Papers.arxiv_2511_17279

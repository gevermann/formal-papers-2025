module
/- Source paper attribution (adapted work):
   Original paper copyright (c) 2025 Baptiste Rabecq, Thomas Lee, Andy Sun.
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Rabecq, Thomas Lee, Andy Sun,
   "Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and
   Large-scale Evaluation", arXiv:2510.10832, https://arxiv.org/abs/2510.10832. Original work
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuarticDissipative.Roots
public import PaperLib.Analysis.ODE.QuarticDissipative.Flow
public import PaperLib.Analysis.ODE.QuarticDissipative.StepReformulation
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conductor Heat-Balance Dynamics and Finite Step Reformulation (`arXiv:2510.10832`, Section II)

Section II & Appendix A of Rabecq, Lee, and Sun (`arXiv:2510.10832`): heat-balance ODE `(1)`–`(2)`,
partial fractions, Theorem 1 (`thm:tempsol`), Proposition 2 (`prop:time-monotonicity`), multi-period
evolution `(5)` and repaired vs. literal Proposition 3 reformulations, and temperature feasibility.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2510_10832

open ODE

/-! ### 1. Single-Period Heat Balance and Partial Fractions -/

section SinglePeriod

/-- Physical and linearized weather/convective parameters for a transmission line over `[0, Δ]`. -/
structure LineThermalParams where
  /-- Conductor mass per unit length `m`. -/
  m : ℝ
  /-- Specific heat capacity `c_p`. -/
  c_p : ℝ
  /-- Constant conductor resistivity/resistance `r` (Assumption `ass:resistivity`). -/
  r : ℝ
  /-- Conductor diameter `D₀`. -/
  D₀ : ℝ
  /-- Conductor surface emissivity `ε`. -/
  eps : ℝ
  /-- Stefan–Boltzmann constant `σ`. -/
  sigma : ℝ
  /-- Ambient temperature `T_a` over the interval. -/
  T_a : ℝ
  /-- Solar heat gain `q_s`. -/
  q_s : ℝ
  /-- Linearized convective slope `k_c` (Assumption `ass:lin-conv`). -/
  k_c : ℝ
  /-- Linearized convective intercept `k^{c,0}` (Assumption `ass:lin-conv`). -/
  k_c0 : ℝ
  /-- Positivity of conductor mass `m`. -/
  hm : 0 < m
  /-- Positivity of specific heat capacity `c_p`. -/
  hc_p : 0 < c_p
  /-- Positivity of conductor resistance `r`. -/
  hr : 0 < r
  /-- Positivity of conductor diameter `D₀`. -/
  hD₀ : 0 < D₀
  /-- Positivity of emissivity `ε`. -/
  heps : 0 < eps
  /-- Positivity of Stefan–Boltzmann constant `σ`. -/
  hsigma : 0 < sigma

namespace LineThermalParams

/-- Normalized resistance `r' = r / (m * c_p)`. -/
def r' (P : LineThermalParams) : ℝ := P.r / (P.m * P.c_p)
theorem r'_def (P : LineThermalParams) : P.r' = P.r / (P.m * P.c_p) := by rfl
/-- Linear convective cooling coefficient `K₁ = k_c / (m * c_p)`. -/
def K₁ (P : LineThermalParams) : ℝ := P.k_c / (P.m * P.c_p)
theorem K₁_def (P : LineThermalParams) : P.K₁ = P.k_c / (P.m * P.c_p) := by rfl
/-- Weather-driven baseline forcing `K₀' = (π D₀ ε σ T_a^4 + q_s - k_c0) / (m * c_p)`. -/
def K₀' (P : LineThermalParams) : ℝ :=
  (Real.pi * P.D₀ * P.eps * P.sigma * P.T_a ^ 4 + P.q_s - P.k_c0) / (P.m * P.c_p)
theorem K₀'_def (P : LineThermalParams) : P.K₀' =
    (Real.pi * P.D₀ * P.eps * P.sigma * P.T_a ^ 4 + P.q_s - P.k_c0) / (P.m * P.c_p) := by rfl
/-- Radiative quartic coefficient `K₄ = (π D₀ ε σ) / (m * c_p)`. -/
def K₄ (P : LineThermalParams) : ℝ := (Real.pi * P.D₀ * P.eps * P.sigma) / (P.m * P.c_p)
theorem K₄_def (P : LineThermalParams) :
    P.K₄ = (Real.pi * P.D₀ * P.eps * P.sigma) / (P.m * P.c_p) := by rfl
/-- Total forcing `K₀(ι) = K₀' + r' * ι`. -/
def K₀ (P : LineThermalParams) (ι : ℝ) : ℝ := P.K₀' + P.r' * ι
theorem K₀_def (P : LineThermalParams) (ι : ℝ) : P.K₀ ι = P.K₀' + P.r' * ι := by rfl

theorem K₄_pos (P : LineThermalParams) : 0 < P.K₄ := by
  rw [K₄_def]; exact div_pos
    (mul_pos (mul_pos (mul_pos Real.pi_pos P.hD₀) P.heps) P.hsigma) (mul_pos P.hm P.hc_p)

theorem r'_pos (P : LineThermalParams) : 0 < P.r' := by
  rw [r'_def]; exact div_pos P.hr (mul_pos P.hm P.hc_p)

end LineThermalParams

/-- Radiative heat loss `q^r(T) = π D₀ ε σ (T^4 - T_a^4)`. -/
def radiativeCooling (P : LineThermalParams) (T : ℝ) : ℝ :=
  Real.pi * P.D₀ * P.eps * P.sigma * (T ^ 4 - P.T_a ^ 4)

@[simp] theorem radiativeCooling_apply (P : LineThermalParams) (T : ℝ) :
    radiativeCooling P T = Real.pi * P.D₀ * P.eps * P.sigma * (T ^ 4 - P.T_a ^ 4) := by rfl

/-- Linearized convective heat loss `q^c(T) = k_c * T + k_c0` (Assumption 3). -/
def convectiveCooling (P : LineThermalParams) (T : ℝ) : ℝ := P.k_c * T + P.k_c0

@[simp] theorem convectiveCooling_apply (P : LineThermalParams) (T : ℝ) :
    convectiveCooling P T = P.k_c * T + P.k_c0 := by rfl

/-- Conductor heat-balance ODE on `[0, Δ]` under Assumptions 1–3 (`eq:heat_balance`). -/
def SatisfiesHeatBalanceODE (P : LineThermalParams) (Δ ι : ℝ) (T : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) Δ, DifferentiableAt ℝ T τ ∧
    P.m * P.c_p * deriv T τ = P.r * ι + P.q_s - convectiveCooling P (T τ) - radiativeCooling P (T τ)

@[simp] theorem satisfiesHeatBalanceODE_iff (P : LineThermalParams) (Δ ι : ℝ) (T : ℝ → ℝ) :
    SatisfiesHeatBalanceODE P Δ ι T ↔
      ∀ τ ∈ Icc (0 : ℝ) Δ, DifferentiableAt ℝ T τ ∧
        P.m * P.c_p * deriv T τ =
          P.r * ι + P.q_s - convectiveCooling P (T τ) - radiativeCooling P (T τ) := by rfl

/-- Equivalence between physical heat-balance `(1)` and normalized quartic ODE `(2)`. -/
theorem heatBalanceODE_iff_quarticDissipativeODE (P : LineThermalParams) (Δ ι : ℝ) (T : ℝ → ℝ) :
    SatisfiesHeatBalanceODE P Δ ι T ↔ ∀ τ ∈ Icc (0 : ℝ) Δ,
      HasDerivAt T (-P.K₄ * (T τ) ^ 4 - P.K₁ * T τ + (P.K₀' + P.r' * ι)) τ := by
  have hmc : P.m * P.c_p ≠ 0 := (mul_pos P.hm P.hc_p).ne'
  have hrhs : ∀ x : ℝ, (P.r * ι + P.q_s - convectiveCooling P x - radiativeCooling P x) /
      (P.m * P.c_p) = -P.K₄ * x ^ 4 - P.K₁ * x + (P.K₀' + P.r' * ι) := fun x ↦ by
    rw [convectiveCooling_apply, radiativeCooling_apply, LineThermalParams.K₄_def,
      LineThermalParams.K₁_def, LineThermalParams.K₀'_def, LineThermalParams.r'_def]
    field_simp [hmc]; ring
  refine ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ⟨(h τ hτ).differentiableAt, ?_⟩⟩
  · refine (h τ hτ).1.hasDerivAt.congr_deriv ?_; rw [← hrhs (T τ),
    eq_div_iff hmc]; linarith [(h τ hτ).2]
  · rw [(h τ hτ).deriv, ← hrhs (T τ)]; exact mul_div_cancel₀ _ hmc

/-- Appendix A partial fraction algebraic identity for `(T - s₁)(T + s₂)(T^2 - p T + q)`. -/
theorem partialFraction_quarticPoly_of_roots {s₁ s₂ T : ℝ}
    (hden : (T - s₁) * (T + s₂) * (T ^ 2 - (s₂ - s₁) * T + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2)) ≠ 0)
    (hg : (s₁ + s₂) *
      ((3 * s₂ ^ 2 - 2 * s₁ * s₂ + s₁ ^ 2) * (3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2)) ≠ 0) :
    let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g := (3 * s₂ ^ 2 - 2 * s₁ * s₂ + s₁ ^ 2) * (3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2)
    let A := (3 * s₂ ^ 2 - 2 * s₁ * s₂ + s₁ ^ 2) / ((s₁ + s₂) * g)
    let C := -(3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2) / ((s₁ + s₂) * g)
    let B := -A - C; let D := (s₁ ^ 2 - 4 * s₁ * s₂ + s₂ ^ 2) / g
    1 / ((T - s₁) * (T + s₂) * (T ^ 2 - p * T + q)) =
      A / (T - s₁) + C / (T + s₂) + (B * T + D) / (T ^ 2 - p * T + q) := by
  intro p q g A C B D
  have h1 : T - s₁ ≠ 0 := fun h ↦ hden (by simp [h])
  have h2 : T + s₂ ≠ 0 := fun h ↦ hden (by simp [h])
  have h3 : T ^ 2 - p * T + q ≠ 0 := fun h ↦ hden (by simp [p, q, h])
  have hsum : s₁ + s₂ ≠ 0 := left_ne_zero_of_mul hg; have hg' : g ≠ 0 := right_ne_zero_of_mul hg
  have h12 : (T - s₁) * (T + s₂) ≠ 0 := mul_ne_zero h1 h2
  rw [div_add_div _ _ h1 h2, div_add_div _ _ h12 h3, div_eq_div_iff hden (mul_ne_zero h12 h3)]
  dsimp only [A, B, C, D]; generalize hg_eq : g = G at hg' ⊢
  field_simp [hsum, hg']; subst hg_eq; dsimp only [g, p, q]; ring

/-- Appendix A partial fraction identity specialized to `quarticDissipativePoly`. -/
theorem partialFraction_quarticPoly (P : LineThermalParams) (ι T : ℝ) (hK₀ : 0 < P.K₀ ι)
    (hTs₁ : T ≠ quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι))
    (hTs₂ : T ≠ quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι)) :
    let s₁ := quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι)
    let s₂ := quarticDissipativeNegRootMag P.K₄ P.K₁ (P.K₀ ι)
    let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g := (3 * s₂ ^ 2 - 2 * s₁ * s₂ + s₁ ^ 2) * (3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2)
    let A := (3 * s₂ ^ 2 - 2 * s₁ * s₂ + s₁ ^ 2) / ((s₁ + s₂) * g)
    let C := -(3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2) / ((s₁ + s₂) * g)
    let B := -A - C; let D := (s₁ ^ 2 - 4 * s₁ * s₂ + s₂ ^ 2) / g
    1 / (quarticDissipativePoly P.K₄ P.K₁ (P.K₀ ι)).eval T =
      A / (T - s₁) + C / (T + s₂) + (B * T + D) / (T ^ 2 - p * T + q) := by
  dsimp only
  have hs₁ := quarticDissipativePosRoot_pos P.K₄_pos hK₀ P.K₁
  have hs₂ := quarticDissipativeNegRootMag_pos P.K₄_pos hK₀ P.K₁
  obtain ⟨-, hg₁, hg₂, -, -, -, hquad⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  rw [eval_quarticDissipativePoly_eq_factor P.K₄_pos hK₀ P.K₁ T]
  refine partialFraction_quarticPoly_of_roots ?_
    (mul_ne_zero (add_pos hs₁ hs₂).ne' (mul_ne_zero (by linarith) hg₁.ne'))
  have h2 : T + quarticDissipativeNegRootMag P.K₄ P.K₁ (P.K₀ ι) ≠ 0 := by
    rw [quarticDissipativeNegRootMag_def]; exact fun h ↦ hTs₂ (by linarith)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hTs₁) h2) (hquad T).ne'

end SinglePeriod

/-! ### 2. Closed-Form Solution (Theorem 1) -/

section Theorem1

/-- Theorem 1 (part 2): unique positive root `s₁ > 0` and unique negative root `-s₂ < 0`. -/
theorem thm1_distinct_roots (P : LineThermalParams) (ι : ℝ) (hK₀ : 0 < P.K₀ ι) :
    (∃! s₁ : ℝ, 0 < s₁ ∧ (quarticDissipativePoly P.K₄ P.K₁ (P.K₀ ι)).eval s₁ = 0) ∧
      (∃! r₂ : ℝ, r₂ < 0 ∧ (quarticDissipativePoly P.K₄ P.K₁ (P.K₀ ι)).eval r₂ = 0) ∧
      quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι) <
        quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι) :=
  ⟨existsUnique_posRoot_quarticDissipativePoly P.K₄_pos hK₀ P.K₁,
    existsUnique_negRoot_quarticDissipativePoly P.K₄_pos hK₀ P.K₁,
    (quarticDissipativeNegRoot_neg P.K₄_pos hK₀ P.K₁).trans
      (quarticDissipativePosRoot_pos P.K₄_pos hK₀ P.K₁)⟩

/-- Root-parameterized closed-form time formula matching eq. `(4)` (`eq:solT`). -/
theorem eq_solT_of_roots {s₁ s₂ T₀ T : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hT₀ : -s₂ < T₀) (hT : -s₂ < T) (K₄ : ℝ) :
    let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ T =
      (1 / K₄) * (((s₂ - s₁) / (g₁ * g₂)) *
          Real.log (|T ^ 2 - p * T + q| / |T₀ ^ 2 - p * T₀ + q|) -
        (1 / (s₁ + s₂)) * ((1 / g₁) * Real.log (|T - s₁| / |T₀ - s₁|) -
          (1 / g₂) * Real.log (|T + s₂| / |T₀ + s₂|)) +
        (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * T - p) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))) := by
  intro p q g₁ g₂ g₃
  obtain ⟨-, -, -, -, -, -, hquad⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  rw [quarticDissipativeTimeOfRoots_def]; dsimp only
  rw [abs_div, abs_of_pos (by linarith : 0 < T + s₂), abs_of_pos (by linarith : 0 < T₀ + s₂),
    abs_of_pos (hquad T), abs_of_pos (hquad T₀)]
  dsimp only [p, q, g₁, g₂, g₃]; field_simp; ring

/-- Theorem 1 (part 3): closed-form time integral `τ(T)` in terms of `LineThermalParams`. -/
theorem thm1_closedFormTimeFormula (P : LineThermalParams) (ι T₀ T : ℝ)
    (hK₀ : 0 < P.K₀ ι) (hT₀ : quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι) < T₀)
    (hT : quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι) < T) :
    let s₁ := quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι)
    let s₂ := quarticDissipativeNegRootMag P.K₄ P.K₁ (P.K₀ ι)
    let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
    quarticDissipativeTime P.K₄ P.K₁ (P.K₀ ι) T₀ T =
      (1 / P.K₄) * (((s₂ - s₁) / (g₁ * g₂)) *
          Real.log (|T ^ 2 - p * T + q| / |T₀ ^ 2 - p * T₀ + q|) -
        (1 / (s₁ + s₂)) * ((1 / g₁) * Real.log (|T - s₁| / |T₀ - s₁|) -
          (1 / g₂) * Real.log (|T + s₂| / |T₀ + s₂|)) +
        (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * T - p) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))) := by
  dsimp only; rw [quarticDissipativeTime_def]
  exact eq_solT_of_roots (quarticDissipativePosRoot_pos P.K₄_pos hK₀ P.K₁)
    (quarticDissipativeNegRootMag_pos P.K₄_pos hK₀ P.K₁)
    (by rwa [quarticDissipativeNegRootMag_def, neg_neg])
    (by rwa [quarticDissipativeNegRootMag_def, neg_neg]) P.K₄

/-- Theorem 1: global forward ODE solution, uniqueness, and closed-form time inversion. -/
theorem thm1_closedFormSolution (P : LineThermalParams) (Δ ι T₀ : ℝ)
    (hK₀ : 0 < P.K₀ ι) (hT₀ : quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι) < T₀) :
    let sol := quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀
    sol 0 = T₀ ∧ SatisfiesHeatBalanceODE P Δ ι sol ∧
      (∀ τ ∈ Ici (0 : ℝ),
        HasDerivAt sol (-P.K₄ * sol τ ^ 4 - P.K₁ * sol τ + (P.K₀' + P.r' * ι)) τ) ∧
      (∀ T : ℝ → ℝ, T 0 = T₀ →
        (∀ τ ∈ Ici (0 : ℝ),
          HasDerivAt T (-P.K₄ * T τ ^ 4 - P.K₁ * T τ + (P.K₀' + P.r' * ι)) τ) →
        EqOn T sol (Ici 0)) ∧
      (T₀ ≠ quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι) →
        ∀ τ : ℝ, 0 ≤ τ → quarticDissipativeTime P.K₄ P.K₁ (P.K₀ ι) T₀ (sol τ) = τ) := by
  dsimp only
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt (quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀)
        (-P.K₄ * (quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀ τ) ^ 4 -
          P.K₁ * quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀ τ + (P.K₀' + P.r' * ι)) τ :=
    fun τ hτ ↦ by
      have h := hasDerivAt_quarticDissipativeSol P.K₄_pos hK₀ P.K₁ hT₀ hτ
      rwa [quarticDissipativeRHS_def, LineThermalParams.K₀_def] at h
  refine ⟨quarticDissipativeSol_zero P.K₄_pos hK₀ P.K₁ hT₀,
    (heatBalanceODE_iff_quarticDissipativeODE P Δ ι _).mpr fun τ hτ ↦ hderiv τ hτ.1,
    hderiv, fun T hT0 hTd ↦ ?_, fun hne τ hτ ↦
      quarticDissipativeTime_quarticDissipativeSol P.K₄_pos hK₀ P.K₁ hT₀ hne hτ⟩
  refine eqOn_Ici_of_hasDerivWithinAt_quarticDissipativeODE (K₁ := P.K₁) (K₀ := P.K₀ ι)
    P.K₄_pos.le (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    (hT0.trans (quarticDissipativeSol_zero P.K₄_pos hK₀ P.K₁ hT₀).symm)
  · rw [quarticDissipativeRHS_def, LineThermalParams.K₀_def]; exact (hTd τ hτ).hasDerivWithinAt
  · rw [quarticDissipativeRHS_def, LineThermalParams.K₀_def]; exact (hderiv τ hτ).hasDerivWithinAt

end Theorem1

/-! ### 3. Steady-State Temperature and Monotonicity (Proposition 2) -/

section SteadyStateAndMonotonicity

/-- Steady-state conductor temperature `s₁` as the limit as `τ → ∞`. -/
def steadyStateTemp (P : LineThermalParams) (ι : ℝ) : ℝ :=
  quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι)

theorem steadyStateTemp_def (P : LineThermalParams) (ι : ℝ) :
    steadyStateTemp P ι = quarticDissipativePosRoot P.K₄ P.K₁ (P.K₀ ι) := by rfl

theorem steadyStateTemp_pos (P : LineThermalParams) (ι : ℝ) (hK₀ : 0 < P.K₀ ι) :
    0 < steadyStateTemp P ι := quarticDissipativePosRoot_pos P.K₄_pos hK₀ P.K₁

theorem steadyStateTemp_eq (P : LineThermalParams) (ι : ℝ) (hK₀ : 0 < P.K₀ ι) :
    P.K₄ * steadyStateTemp P ι ^ 4 + P.K₁ * steadyStateTemp P ι = P.K₀ ι :=
  quarticDissipative_posRoot_eq P.K₄_pos hK₀ P.K₁

/-- Proposition 2 (part 1): convergence `T(τ) → s₁` as `τ → ∞`. -/
theorem prop2_tendsto_steadyState (P : LineThermalParams) (ι T₀ : ℝ)
    (hK₀ : 0 < P.K₀ ι) (hT₀ : quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι) < T₀) :
    Tendsto (quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀) atTop (𝓝 (steadyStateTemp P ι)) :=
  tendsto_quarticDissipativeSol_atTop P.K₄_pos hK₀ P.K₁ hT₀

/-- Proposition 2 (part 2): strict monotone decrease to `s₁` when `T₀ > s₁`. -/
theorem prop2_strictAnti_of_gt (P : LineThermalParams) (ι T₀ : ℝ)
    (hK₀ : 0 < P.K₀ ι) (hT₀ : steadyStateTemp P ι < T₀) :
    StrictAntiOn (quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀) (Ici 0) :=
  strictAntiOn_quarticDissipativeSol_of_gt P.K₄_pos hK₀ P.K₁ hT₀

/-- Proposition 2 (part 3): strict monotone increase to `s₁` when `-s₂ < T₀ < s₁`. -/
theorem prop2_strictMono_of_lt (P : LineThermalParams) (ι T₀ : ℝ)
    (hK₀ : 0 < P.K₀ ι) (hT₀_lo : quarticDissipativeNegRoot P.K₄ P.K₁ (P.K₀ ι) < T₀)
    (hT₀_hi : T₀ < steadyStateTemp P ι) :
    StrictMonoOn (quarticDissipativeSol P.K₄ P.K₁ (P.K₀ ι) T₀) (Ici 0) :=
  strictMonoOn_quarticDissipativeSol_of_lt P.K₄_pos hK₀ P.K₁ hT₀_lo hT₀_hi

end SteadyStateAndMonotonicity

/-! ### 4. Multi-Period Evolution and Finite Step Reformulation (Proposition 3) -/

section MultiPeriod

/-- Multi-period physical and weather parameters for a line across `M` dispatch periods. -/
structure MultiPeriodLineThermalParams (M : ℕ) where
  /-- Conductor mass per unit length `m`. -/
  m : ℝ
  /-- Specific heat capacity `c_p`. -/
  c_p : ℝ
  /-- Constant conductor resistance `r`. -/
  r : ℝ
  /-- Conductor diameter `D₀`. -/
  D₀ : ℝ
  /-- Conductor surface emissivity `ε`. -/
  eps : ℝ
  /-- Stefan–Boltzmann constant `σ`. -/
  sigma : ℝ
  /-- Ambient temperature profile `T_{a, t}` at each period `t`. -/
  T_a : Fin M → ℝ
  /-- Solar heat gain profile `q_{s, t}` at each period `t`. -/
  q_s : Fin M → ℝ
  /-- Convective slope profile `k_{c, t}` at each period `t`. -/
  k_c : Fin M → ℝ
  /-- Convective intercept profile `k^{c,0}_t` at each period `t`. -/
  k_c0 : Fin M → ℝ
  /-- Positivity of conductor mass `m`. -/
  hm : 0 < m
  /-- Positivity of specific heat capacity `c_p`. -/
  hc_p : 0 < c_p
  /-- Positivity of conductor resistance `r`. -/
  hr : 0 < r
  /-- Positivity of conductor diameter `D₀`. -/
  hD₀ : 0 < D₀
  /-- Positivity of emissivity `ε`. -/
  heps : 0 < eps
  /-- Positivity of Stefan–Boltzmann constant `σ`. -/
  hsigma : 0 < sigma

namespace MultiPeriodLineThermalParams

/-- Single-period thermal parameter record extracted at period `t : Fin M`. -/
def periodParams {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    LineThermalParams where
  m := L.m; c_p := L.c_p; r := L.r; D₀ := L.D₀; eps := L.eps; sigma := L.sigma
  T_a := L.T_a t; q_s := L.q_s t; k_c := L.k_c t; k_c0 := L.k_c0 t
  hm := L.hm; hc_p := L.hc_p; hr := L.hr; hD₀ := L.hD₀; heps := L.heps; hsigma := L.hsigma

theorem periodParams_def {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    L.periodParams t =
      { m := L.m, c_p := L.c_p, r := L.r, D₀ := L.D₀, eps := L.eps, sigma := L.sigma,
        T_a := L.T_a t, q_s := L.q_s t, k_c := L.k_c t, k_c0 := L.k_c0 t,
        hm := L.hm, hc_p := L.hc_p, hr := L.hr, hD₀ := L.hD₀,
        heps := L.heps, hsigma := L.hsigma } := by rfl

@[simp] theorem periodParams_m {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).m = L.m := by rfl
@[simp] theorem periodParams_c_p {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).c_p = L.c_p := by rfl
@[simp] theorem periodParams_r {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).r = L.r := by rfl
@[simp] theorem periodParams_D₀ {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).D₀ = L.D₀ := by rfl
@[simp] theorem periodParams_eps {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).eps = L.eps := by rfl
@[simp] theorem periodParams_sigma {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).sigma = L.sigma := by rfl
@[simp] theorem periodParams_T_a {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).T_a = L.T_a t := by rfl
@[simp] theorem periodParams_q_s {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).q_s = L.q_s t := by rfl
@[simp] theorem periodParams_k_c {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).k_c = L.k_c t := by rfl
@[simp] theorem periodParams_k_c0 {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).k_c0 = L.k_c0 t := by rfl

@[simp] theorem periodParams_K₄ {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).K₄ = (Real.pi * L.D₀ * L.eps * L.sigma) / (L.m * L.c_p) := by
  rw [LineThermalParams.K₄_def]; rfl
@[simp] theorem periodParams_K₁ {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).K₁ = L.k_c t / (L.m * L.c_p) := by
  rw [LineThermalParams.K₁_def]; rfl
@[simp] theorem periodParams_r' {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).r' = L.r / (L.m * L.c_p) := by
  rw [LineThermalParams.r'_def]; rfl
@[simp] theorem periodParams_K₀' {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) :
    (L.periodParams t).K₀' =
      (Real.pi * L.D₀ * L.eps * L.sigma * (L.T_a t) ^ 4 + L.q_s t - L.k_c0 t) /
        (L.m * L.c_p) := by
  rw [LineThermalParams.K₀'_def]; rfl
@[simp] theorem periodParams_K₀ {M : ℕ} (L : MultiPeriodLineThermalParams M) (t : Fin M) (ι : ℝ) :
    (L.periodParams t).K₀ ι = (Real.pi * L.D₀ * L.eps * L.sigma * (L.T_a t) ^ 4 +
      L.r * ι + L.q_s t - L.k_c0 t) / (L.m * L.c_p) := by
  rw [LineThermalParams.K₀_def, LineThermalParams.K₀'_def, LineThermalParams.r'_def]
  dsimp [periodParams]; ring

end MultiPeriodLineThermalParams

/-- Multi-period recursive temperature evolution `T_t = f_{W_t, Δ}(T_{t-1}, ι_t)`. -/
def multiStepTempEvol {M : ℕ} (L : MultiPeriodLineThermalParams M) (Δ T₀ : ℝ)
    (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) : Prop :=
  T 0 = T₀ ∧ ∀ t : Fin M, T t.succ = quarticDissipativeFlow
    (L.periodParams t).K₄ (L.periodParams t).K₁ (L.periodParams t).K₀'
    (L.periodParams t).r' Δ (T t.castSucc) (ι t)

@[simp] theorem multiStepTempEvol_iff {M : ℕ} (L : MultiPeriodLineThermalParams M) (Δ T₀ : ℝ)
    (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) :
    multiStepTempEvol L Δ T₀ ι T ↔
      T 0 = T₀ ∧ ∀ t : Fin M, T t.succ = quarticDissipativeFlow
        (L.periodParams t).K₄ (L.periodParams t).K₁ (L.periodParams t).K₀'
        (L.periodParams t).r' Δ (T t.castSucc) (ι t) := by rfl

/-- Equations `(6a)–(6j)` relating period coefficients `(K₀, K₁, K₄)` to roots `(s₁, -s₂)`. -/
def PeriodRootSystem {M : ℕ} (L : MultiPeriodLineThermalParams M) (ι : Fin M → ℝ)
    (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ : Fin M → ℝ) : Prop :=
  ∀ t : Fin M, 0 < s₁ t ∧ 0 < s₂ t ∧
    K₀ t = (Real.pi * L.D₀ * L.eps * L.sigma * (L.T_a t) ^ 4 +
      L.r * ι t + L.q_s t - L.k_c0 t) / (L.m * L.c_p) ∧
    K₁ t = L.k_c t / (L.m * L.c_p) ∧
    K₄ = (Real.pi * L.D₀ * L.eps * L.sigma) / (L.m * L.c_p) ∧
    g₁ t = 3 * s₁ t ^ 2 - 2 * s₁ t * s₂ t + s₂ t ^ 2 ∧
    g₂ t = s₁ t ^ 2 - 2 * s₁ t * s₂ t + 3 * s₂ t ^ 2 ∧
    g₃ t = 3 * s₁ t ^ 2 - 2 * s₁ t * s₂ t + 3 * s₂ t ^ 2 ∧
    p t = s₂ t - s₁ t ∧ q t = s₁ t ^ 2 - s₁ t * s₂ t + s₂ t ^ 2 ∧
    K₁ t = K₄ * p t * (s₁ t ^ 2 + s₂ t ^ 2) ∧ K₀ t = K₄ * q t * s₁ t * s₂ t

@[simp] theorem periodRootSystem_iff {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (ι K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ : Fin M → ℝ) :
    PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ↔
      ∀ t : Fin M, 0 < s₁ t ∧ 0 < s₂ t ∧
        K₀ t = (Real.pi * L.D₀ * L.eps * L.sigma * (L.T_a t) ^ 4 +
          L.r * ι t + L.q_s t - L.k_c0 t) / (L.m * L.c_p) ∧
        K₁ t = L.k_c t / (L.m * L.c_p) ∧
        K₄ = (Real.pi * L.D₀ * L.eps * L.sigma) / (L.m * L.c_p) ∧
        g₁ t = 3 * s₁ t ^ 2 - 2 * s₁ t * s₂ t + s₂ t ^ 2 ∧
        g₂ t = s₁ t ^ 2 - 2 * s₁ t * s₂ t + 3 * s₂ t ^ 2 ∧
        g₃ t = 3 * s₁ t ^ 2 - 2 * s₁ t * s₂ t + 3 * s₂ t ^ 2 ∧
        p t = s₂ t - s₁ t ∧ q t = s₁ t ^ 2 - s₁ t * s₂ t + s₂ t ^ 2 ∧
        K₁ t = K₄ * p t * (s₁ t ^ 2 + s₂ t ^ 2) ∧ K₀ t = K₄ * q t * s₁ t * s₂ t := by rfl

/-- Repaired finite-dimensional algebraic reformulation `(6a)–(6n)` with `Δ * K₄` in `(6n)`. -/
def FiniteTempReformulation {M : ℕ} (L : MultiPeriodLineThermalParams M) (Δ T₀ : ℝ)
    (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) : Prop :=
  T 0 = T₀ ∧
    ∃ (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ h₁ h₂ hquad : Fin M → ℝ),
      PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ∧
      ∀ t : Fin M,
        (T t.castSucc - s₁ t) * Real.exp (h₁ t) = T t.succ - s₁ t ∧
        (T t.castSucc + s₂ t) * Real.exp (h₂ t) = T t.succ + s₂ t ∧
        Real.exp (hquad t) = (T t.succ ^ 2 - p t * T t.succ + q t) /
          (T t.castSucc ^ 2 - p t * T t.castSucc + q t) ∧
        Δ * K₄ = -(1 / (s₁ t + s₂ t)) * (h₁ t / g₁ t - h₂ t / g₂ t) +
          ((s₂ t - s₁ t) / (g₁ t * g₂ t)) * hquad t +
          (4 * s₁ t * s₂ t / (g₁ t * g₂ t * Real.sqrt (g₃ t))) *
            (Real.arctan ((2 * T t.succ - p t) / Real.sqrt (g₃ t)) -
             Real.arctan ((2 * T t.castSucc - p t) / Real.sqrt (g₃ t)))

@[simp] theorem finiteTempReformulation_iff {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (Δ T₀ : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) :
    FiniteTempReformulation L Δ T₀ ι T ↔
      T 0 = T₀ ∧
        ∃ (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ h₁ h₂ hquad : Fin M → ℝ),
          PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ∧
          ∀ t : Fin M,
            (T t.castSucc - s₁ t) * Real.exp (h₁ t) = T t.succ - s₁ t ∧
            (T t.castSucc + s₂ t) * Real.exp (h₂ t) = T t.succ + s₂ t ∧
            Real.exp (hquad t) = (T t.succ ^ 2 - p t * T t.succ + q t) /
              (T t.castSucc ^ 2 - p t * T t.castSucc + q t) ∧
            Δ * K₄ = -(1 / (s₁ t + s₂ t)) * (h₁ t / g₁ t - h₂ t / g₂ t) +
              ((s₂ t - s₁ t) / (g₁ t * g₂ t)) * hquad t +
              (4 * s₁ t * s₂ t / (g₁ t * g₂ t * Real.sqrt (g₃ t))) *
                (Real.arctan ((2 * T t.succ - p t) / Real.sqrt (g₃ t)) -
                 Real.arctan ((2 * T t.castSucc - p t) / Real.sqrt (g₃ t))) := by rfl

/-- Literal paper `(6a)–(6n)` with `K₄` instead of `Δ * K₄` on the LHS of `(6n)`. -/
def LiteralPaperFiniteTempReformulation {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (_Δ T₀ : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) : Prop :=
  T 0 = T₀ ∧
    ∃ (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ h₁ h₂ hquad : Fin M → ℝ),
      PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ∧
      ∀ t : Fin M,
        (T t.castSucc - s₁ t) * Real.exp (h₁ t) = T t.succ - s₁ t ∧
        (T t.castSucc + s₂ t) * Real.exp (h₂ t) = T t.succ + s₂ t ∧
        Real.exp (hquad t) = (T t.succ ^ 2 - p t * T t.succ + q t) /
          (T t.castSucc ^ 2 - p t * T t.castSucc + q t) ∧
        K₄ = -(1 / (s₁ t + s₂ t)) * (h₁ t / g₁ t - h₂ t / g₂ t) +
          ((s₂ t - s₁ t) / (g₁ t * g₂ t)) * hquad t +
          (4 * s₁ t * s₂ t / (g₁ t * g₂ t * Real.sqrt (g₃ t))) *
            (Real.arctan ((2 * T t.succ - p t) / Real.sqrt (g₃ t)) -
             Real.arctan ((2 * T t.castSucc - p t) / Real.sqrt (g₃ t)))

@[simp] theorem literalPaperFiniteTempReformulation_iff {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (Δ T₀ : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) :
    LiteralPaperFiniteTempReformulation L Δ T₀ ι T ↔
      T 0 = T₀ ∧
        ∃ (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ h₁ h₂ hquad : Fin M → ℝ),
          PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ∧
          ∀ t : Fin M,
            (T t.castSucc - s₁ t) * Real.exp (h₁ t) = T t.succ - s₁ t ∧
            (T t.castSucc + s₂ t) * Real.exp (h₂ t) = T t.succ + s₂ t ∧
            Real.exp (hquad t) = (T t.succ ^ 2 - p t * T t.succ + q t) /
              (T t.castSucc ^ 2 - p t * T t.castSucc + q t) ∧
            K₄ = -(1 / (s₁ t + s₂ t)) * (h₁ t / g₁ t - h₂ t / g₂ t) +
              ((s₂ t - s₁ t) / (g₁ t * g₂ t)) * hquad t +
              (4 * s₁ t * s₂ t / (g₁ t * g₂ t * Real.sqrt (g₃ t))) *
                (Real.arctan ((2 * T t.succ - p t) / Real.sqrt (g₃ t)) -
                 Real.arctan ((2 * T t.castSucc - p t) / Real.sqrt (g₃ t))) := by rfl

private def stepLogEq (K₄ τ_eff s₁ s₂ T₀ T₁ : ℝ) : Prop :=
  let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2; let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  ∃ h₁ h₂ hq : ℝ, (T₀ - s₁) * Real.exp h₁ = T₁ - s₁ ∧ (T₀ + s₂) * Real.exp h₂ = T₁ + s₂ ∧
    Real.exp hq = (T₁ ^ 2 - p * T₁ + q) / (T₀ ^ 2 - p * T₀ + q) ∧
    τ_eff * K₄ = -(1 / (s₁ + s₂)) * (h₁ / g₁ - h₂ / g₂) + ((s₂ - s₁) / (g₁ * g₂)) * hq +
      (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
        (Real.arctan ((2 * T₁ - p) / Real.sqrt g₃) - Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))

private lemma sol_nonneg {K₄ K₀ T₀ Δ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : 0 ≤ T₀) (hΔ : 0 ≤ Δ) : 0 ≤ quarticDissipativeSol K₄ K₁ K₀ T₀ Δ := by
  have hneg := quarticDissipativeNegRoot_lt_of_nonneg hK₄ hK₀ hT₀ K₁
  rcases lt_trichotomy T₀ (quarticDissipativePosRoot K₄ K₁ K₀) with hlt | rfl | hgt
  · exact hT₀.trans (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hneg hlt hΔ).1
  · rw [quarticDissipativeSol_posRoot hK₄ hK₀]; exact (quarticDissipativePosRoot_pos hK₄ hK₀ K₁).le
  · exact (quarticDissipativePosRoot_pos hK₄ hK₀ K₁).le.trans
      (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hgt hΔ).1.le

private lemma stepEq_of_roots_iff_logs {s₁ s₂ T₀ T₁ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hT₀ : -s₂ < T₀) (hT₁ : -s₂ < T₁) (K₄ τ_eff : ℝ) :
    (T₀ - s₁) * Real.exp (quarticDissipativeExponentOfRoots K₄ τ_eff s₁ s₂ T₀ T₁) = T₁ - s₁ ↔
      stepLogEq K₄ τ_eff s₁ s₂ T₀ T₁ := by
  dsimp only [stepLogEq]
  set p := s₂ - s₁; set q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  set g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2; set g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  set g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  obtain ⟨-, hg₁, hg₂, hg₃, -, -, hquad_pos⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  have hsum : s₁ + s₂ ≠ 0 := (add_pos hs₁ hs₂).ne'
  have hg₁_ne : g₁ ≠ 0 := hg₁.ne'; have hg₂_ne : g₂ ≠ 0 := hg₂.ne'
  have hsqrt : Real.sqrt g₃ ≠ 0 := (Real.sqrt_pos.mpr hg₃).ne'; have hT₀_s₂ : T₀ + s₂ ≠ 0 := by
    linarith
  set L₂ := Real.log ((T₁ + s₂) / (T₀ + s₂))
  set L₃ := Real.log ((T₁ ^ 2 - p * T₁ + q) / (T₀ ^ 2 - p * T₀ + q))
  set A := Real.arctan ((2 * T₁ - p) / Real.sqrt g₃) - Real.arctan ((2 * T₀ - p) / Real.sqrt g₃)
  have hexp_def : quarticDissipativeExponentOfRoots K₄ τ_eff s₁ s₂ T₀ T₁ =
      (-K₄ * (s₁ + s₂) * g₁ * τ_eff) + (g₁ / g₂) * L₂ + ((s₁ + s₂) * p / g₂) * L₃ +
        (4 * (s₁ + s₂) * s₁ * s₂ / (g₂ * Real.sqrt g₃)) * A :=
    quarticDissipativeExponentOfRoots_def K₄ τ_eff s₁ s₂ T₀ T₁
  refine ⟨fun hstep ↦ ⟨_, L₂, L₃, hstep, ?_,
    Real.exp_log (div_pos (hquad_pos T₁) (hquad_pos T₀)), ?_⟩, ?_⟩
  · rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp [hT₀_s₂]
  · rw [hexp_def]; field_simp [hsum, hg₁_ne, hg₂_ne, hsqrt]; ring
  · rintro ⟨h₁, h₂, hquad, hk, hl, hm, hn⟩
    have hh₂ : h₂ = L₂ := by
      have hexp : Real.exp h₂ = (T₁ + s₂) / (T₀ + s₂) := by field_simp [hT₀_s₂]; linarith
      simpa only [Real.log_exp] using congrArg Real.log hexp
    have hhq : hquad = L₃ := by simpa only [Real.log_exp] using congrArg Real.log hm
    have hh₁ : h₁ = quarticDissipativeExponentOfRoots K₄ τ_eff s₁ s₂ T₀ T₁ := by
      rw [hexp_def, ← hh₂, ← hhq]
      have hmul := congrArg (fun x ↦ ((s₁ + s₂) * g₁) * x) hn
      have hcomb : ((s₁ + s₂) * g₁) * (-(1 / (s₁ + s₂)) * (h₁ / g₁ - h₂ / g₂) +
          (p / (g₁ * g₂)) * hquad + (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) * A) =
          -h₁ + (g₁ / g₂) * h₂ + ((s₁ + s₂) * p / g₂) * hquad +
            (4 * (s₁ + s₂) * s₁ * s₂ / (g₂ * Real.sqrt g₃)) * A := by
        field_simp [hsum, hg₁_ne, hg₂_ne, hsqrt]; ring
      linarith
    rwa [← hh₁]

private lemma periodRootSystem_roots_eq {M : ℕ} {L : MultiPeriodLineThermalParams M}
    {ι : Fin M → ℝ} {K₀ K₁ : Fin M → ℝ} {K₄ : ℝ} {g₁ g₂ g₃ p q s₁ s₂ : Fin M → ℝ}
    (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t))
    (hsys : PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂) (t : Fin M) :
    s₁ t = steadyStateTemp (L.periodParams t) (ι t) ∧
      s₂ t = quarticDissipativeNegRootMag (L.periodParams t).K₄ (L.periodParams t).K₁
        ((L.periodParams t).K₀ (ι t)) := by
  obtain ⟨hs₁, hs₂, hK₀_e, hK₁_e, hK₄_e, -, -, -, hp_e, hq_e, hK₁_id, hK₀_id⟩ := hsys t
  have hid : ∀ ε : ℝ, (L.periodParams t).K₄ * ε ^ 4 + (L.periodParams t).K₁ * ε =
      (L.periodParams t).K₀ (ι t) ↔
      K₄ * ε ^ 4 + (K₄ * p t * (s₁ t ^ 2 + s₂ t ^ 2)) * ε = K₄ * q t * s₁ t * s₂ t := fun ε ↦ by
    rw [L.periodParams_K₄, L.periodParams_K₁, L.periodParams_K₀, ← hK₄_e, ← hK₁_e, ← hK₀_e,
      hK₁_id, hK₀_id]
  have h1 : (L.periodParams t).K₄ * s₁ t ^ 4 + (L.periodParams t).K₁ * s₁ t =
      (L.periodParams t).K₀ (ι t) := (hid (s₁ t)).mpr (by rw [hp_e, hq_e]; ring)
  have h2 : (quarticDissipativePoly (L.periodParams t).K₄ (L.periodParams t).K₁
      ((L.periodParams t).K₀ (ι t))).eval (-s₂ t) = 0 := by
    rw [eval_quarticDissipativePoly]; have hK₄_pos := (L.periodParams t).K₄_pos
    have hneg_id : (L.periodParams t).K₄ * s₂ t ^ 4 - (L.periodParams t).K₁ * s₂ t =
        (L.periodParams t).K₀ (ι t) := by
      have h := (hid (-s₂ t)).mpr (by rw [hp_e, hq_e]; ring); linear_combination h
    field_simp [hK₄_pos.ne']; linarith
  refine ⟨?_, ?_⟩
  · rw [steadyStateTemp_def]
    exact (quarticDissipativePosRoot_iff_steadyState (L.periodParams t).K₄_pos
      (hK₀ t) hs₁ (L.periodParams t).K₁).mpr h1
  · have hneg := (quarticDissipativeNegRoot_eq_iff (L.periodParams t).K₄_pos
      (hK₀ t) (neg_lt_zero.mpr hs₂) (L.periodParams t).K₁).mp h2
    rw [quarticDissipativeNegRootMag_def, ← hneg, neg_neg]

private lemma singleStep_flow_logs_iff (P : LineThermalParams)
    {τ_eff T_prev T_next ι : ℝ} (hτ : 0 ≤ τ_eff) (hK₀ : 0 < P.K₀ ι) (hT_prev : 0 ≤ T_prev) :
    T_next = quarticDissipativeFlow P.K₄ P.K₁ P.K₀' P.r' τ_eff T_prev ι ↔
      stepLogEq P.K₄ τ_eff (steadyStateTemp P ι)
        (quarticDissipativeNegRootMag P.K₄ P.K₁ (P.K₀ ι)) T_prev T_next := by
  set s₁ := steadyStateTemp P ι; set s₂ := quarticDissipativeNegRootMag P.K₄ P.K₁ (P.K₀ ι)
  have hs₁ := steadyStateTemp_pos P ι hK₀; have hs₂ :=
    quarticDissipativeNegRootMag_pos P.K₄_pos hK₀ P.K₁
  have hneg := quarticDissipativeNegRoot_lt_of_nonneg P.K₄_pos hK₀ hT_prev P.K₁
  have hlo1 : -s₂ < T_prev := by dsimp only [s₂]; rwa [quarticDissipativeNegRootMag_def, neg_neg]
  rw [quarticDissipativeFlow_def]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, hq, hk, hl, hm, hn⟩ ↦ ?_⟩
  · have hlo2 : -s₂ < T_next := by
      rw [h]; dsimp only [s₂]; rw [quarticDissipativeNegRootMag_def, neg_neg]
      exact quarticDissipativeSol_gt_negRoot P.K₄_pos hK₀ P.K₁ hneg hτ
    have hst := (quarticDissipativeSol_eq_iff_stepEq P.K₄_pos hK₀ P.K₁ hneg
      (by dsimp only [s₂] at hlo2; rwa [quarticDissipativeNegRootMag_def,
        neg_neg] at hlo2) hτ).mp h.symm
    rw [quarticDissipativeStepExponent_def] at hst
    exact (stepEq_of_roots_iff_logs hs₁ hs₂ hlo1 hlo2 P.K₄ τ_eff).mp hst
  · have hlo2 : -s₂ < T_next := by
      have hpos : 0 < (T_prev + s₂) * Real.exp h₂ :=
        mul_pos (by linarith) (Real.exp_pos h₂); linarith
    have hst := (stepEq_of_roots_iff_logs hs₁ hs₂ hlo1 hlo2 P.K₄ τ_eff).mpr ⟨h₁, h₂, hq, hk, hl, hm,
      hn⟩
    rw [steadyStateTemp_def, ← quarticDissipativeStepExponent_def] at hst
    exact ((quarticDissipativeSol_eq_iff_stepEq P.K₄_pos hK₀ P.K₁ hneg
      (by dsimp only [s₂] at hlo2; rwa [quarticDissipativeNegRootMag_def,
        neg_neg] at hlo2) hτ).mpr hst).symm

private lemma exists_periodRootSystem {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (ι : Fin M → ℝ) (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t)) :
    ∃ K₀ K₁ K₄ g₁ g₂ g₃ p q, PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q
      (fun t ↦ steadyStateTemp (L.periodParams t) (ι t))
      (fun t ↦ quarticDissipativeNegRootMag (L.periodParams t).K₄ (L.periodParams t).K₁
        ((L.periodParams t).K₀ (ι t))) := by
  let s₁ : Fin M → ℝ := fun t ↦ steadyStateTemp (L.periodParams t) (ι t)
  let s₂ : Fin M → ℝ := fun t ↦
    quarticDissipativeNegRootMag (L.periodParams t).K₄ (L.periodParams t).K₁
      ((L.periodParams t).K₀ (ι t))
  refine ⟨fun t ↦ (L.periodParams t).K₀ (ι t), fun t ↦ (L.periodParams t).K₁,
    (Real.pi * L.D₀ * L.eps * L.sigma) / (L.m * L.c_p),
    fun t ↦ 3 * s₁ t ^ 2 - 2 * s₁ t * s₂ t + s₂ t ^ 2,
    fun t ↦ s₁ t ^ 2 - 2 * s₁ t * s₂ t + 3 * s₂ t ^ 2,
    fun t ↦ 3 * s₁ t ^ 2 - 2 * s₁ t * s₂ t + 3 * s₂ t ^ 2,
    fun t ↦ s₂ t - s₁ t, fun t ↦ s₁ t ^ 2 - s₁ t * s₂ t + s₂ t ^ 2, fun t ↦ ?_⟩
  obtain ⟨hK₁_id, hK₀_id⟩ := quarticDissipative_root_coeff_identities
    (L.periodParams t).K₄_pos (hK₀ t) (L.periodParams t).K₁
  refine ⟨steadyStateTemp_pos _ _ (hK₀ t),
    quarticDissipativeNegRootMag_pos (L.periodParams t).K₄_pos (hK₀ t) (L.periodParams t).K₁,
    L.periodParams_K₀ t (ι t), rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only [s₁, s₂]; rw [steadyStateTemp_def]; simpa [L.periodParams_K₄ t] using hK₁_id
  · dsimp only [s₁, s₂]; rw [steadyStateTemp_def]; simpa [L.periodParams_K₄ t] using hK₀_id

private lemma multiStep_iff_reform {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (τ_eff T₀ : ℝ) (hτ : 0 ≤ τ_eff) (hT₀ : 0 ≤ T₀)
    (ι : Fin M → ℝ) (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t))
    (T : Fin (M + 1) → ℝ) :
    multiStepTempEvol L τ_eff T₀ ι T ↔ FiniteTempReformulation L τ_eff T₀ ι T := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, hstep⟩
    have hT_nn : ∀ i : Fin (M + 1), 0 ≤ T i := Fin.induction (by simpa [h0] using hT₀) fun t ih ↦ by
      rw [hstep t, quarticDissipativeFlow_def]
      exact sol_nonneg (L.periodParams t).K₄_pos (hK₀ t) (L.periodParams t).K₁ ih hτ
    have hex := fun t : Fin M ↦
      (singleStep_flow_logs_iff (L.periodParams t) hτ (hK₀ t) (hT_nn t.castSucc)).mp (hstep t)
    obtain ⟨K₀, K₁, K₄, g₁, g₂, g₃, p, q, hsys⟩ := exists_periodRootSystem L ι hK₀
    refine ⟨h0, K₀, K₁, K₄, g₁, g₂, g₃, p, q, _, _, fun t ↦ (hex t).choose,
      fun t ↦ (hex t).choose_spec.choose, fun t ↦ (hex t).choose_spec.choose_spec.choose, hsys,
      fun t ↦ ?_⟩
    obtain ⟨-, -, -, -, hK₄_e, hg₁_e, hg₂_e, hg₃_e, hp_e, hq_e, -, -⟩ := hsys t
    obtain ⟨hk, hl, hm, hn⟩ := (hex t).choose_spec.choose_spec.choose_spec
    have hK₄_eq : τ_eff * (L.periodParams t).K₄ = τ_eff * K₄ := by rw [L.periodParams_K₄, hK₄_e]
    refine ⟨hk, hl, ?_, ?_⟩
    · rw [hp_e, hq_e]; exact hm
    · rw [← hK₄_eq, hg₁_e, hg₂_e, hg₃_e, hp_e]; exact hn
  · rintro ⟨h0, K₀, K₁, K₄, g₁, g₂, g₃, p, q, s₁', s₂', h₁, h₂, hq, hsys, hstep_eq⟩
    have hstep_of : ∀ t : Fin M, 0 ≤ T t.castSucc →
        T t.succ = quarticDissipativeFlow (L.periodParams t).K₄ (L.periodParams t).K₁
          (L.periodParams t).K₀' (L.periodParams t).r' τ_eff (T t.castSucc) (ι t) := fun t ht ↦ by
      obtain ⟨hs₁_eq, hs₂_eq⟩ := periodRootSystem_roots_eq hK₀ hsys t
      obtain ⟨-, -, -, -, hK₄_e, hg₁_e, hg₂_e, hg₃_e, hp_e, hq_e, -, -⟩ := hsys t
      obtain ⟨hk, hl, hm, hn⟩ := hstep_eq t
      simp only [hs₁_eq, hs₂_eq] at hk hl hm hn
      refine (singleStep_flow_logs_iff (L.periodParams t) hτ (hK₀ t) ht).mpr
        ⟨h₁ t, h₂ t, hq t, hk, hl, ?_, ?_⟩
      · simpa [hp_e, hq_e, hs₁_eq, hs₂_eq] using hm
      · have hK₄_eq : τ_eff * (L.periodParams t).K₄ = τ_eff * K₄ := by rw [L.periodParams_K₄, hK₄_e]
        rw [hK₄_eq]; simpa [hg₁_e, hg₂_e, hg₃_e, hp_e, hs₁_eq, hs₂_eq] using hn
    have hT_nn : ∀ i : Fin (M + 1), 0 ≤ T i := Fin.induction (by simpa [h0] using hT₀) fun t ih ↦ by
      rw [hstep_of t ih, quarticDissipativeFlow_def]
      exact sol_nonneg (L.periodParams t).K₄_pos (hK₀ t) (L.periodParams t).K₁ ih hτ
    exact ⟨h0, fun t ↦ hstep_of t (hT_nn t.castSucc)⟩

/-- Proposition 3 (repaired): equivalence between `(5)` and repaired `(6a)–(6n)`. -/
theorem prop3_multiStepTempEvol_iff_finiteTempReformulation {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (Δ T₀ : ℝ) (hΔ : 0 ≤ Δ) (hT₀ : 0 ≤ T₀)
    (ι : Fin M → ℝ) (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t))
    (T : Fin (M + 1) → ℝ) :
    multiStepTempEvol L Δ T₀ ι T ↔ FiniteTempReformulation L Δ T₀ ι T :=
  multiStep_iff_reform L Δ T₀ hΔ hT₀ ι hK₀ T

/-- Counterexample (`Δ = 2`) showing literal `(6a)–(6n)` disagrees with `(5)` when `Δ ≠ 1`. -/
theorem prop3_literalPaperReformulation_counterexample :
    ∃ (L : MultiPeriodLineThermalParams 1) (T₀ : ℝ) (ι : Fin 1 → ℝ) (T : Fin 2 → ℝ),
      0 ≤ T₀ ∧ (∀ t : Fin 1, 0 < (L.periodParams t).K₀ (ι t)) ∧
        multiStepTempEvol L 2 T₀ ι T ∧ ¬ LiteralPaperFiniteTempReformulation L 2 T₀ ι T := by
  let L : MultiPeriodLineThermalParams 1 :=
    { m := 1, c_p := 1, r := 1, D₀ := 1, eps := 1, sigma := 1 / Real.pi,
      T_a := fun _ ↦ 0, q_s := fun _ ↦ 0, k_c := fun _ ↦ 0, k_c0 := fun _ ↦ 0,
      hm := zero_lt_one, hc_p := zero_lt_one, hr := zero_lt_one,
      hD₀ := zero_lt_one, heps := zero_lt_one, hsigma := one_div_pos.mpr Real.pi_pos }
  let ι : Fin 1 → ℝ := fun _ ↦ 1; let T : Fin 2 → ℝ := ![2, quarticDissipativeSol 1 0 1 2 2]
  have hK₄ : (L.periodParams 0).K₄ = 1 := by
    rw [MultiPeriodLineThermalParams.periodParams_K₄]; dsimp [L]; field_simp [Real.pi_ne_zero]
  have hK₁ : (L.periodParams 0).K₁ = 0 := by
    rw [MultiPeriodLineThermalParams.periodParams_K₁]; norm_num [L]
  have hK₀' : (L.periodParams 0).K₀' = 0 := by
    rw [LineThermalParams.K₀'_def]; norm_num [MultiPeriodLineThermalParams.periodParams, L]
  have hr' : (L.periodParams 0).r' = 1 := by
    rw [MultiPeriodLineThermalParams.periodParams_r']; norm_num [L]
  have hK₀ : ∀ t : Fin 1, 0 < (L.periodParams t).K₀ (ι t) := fun t ↦ by
    obtain rfl : t = 0 := Fin.ext (by omega); rw [LineThermalParams.K₀_def, hK₀', hr']; norm_num [ι]
  refine ⟨L, 2, ι, T, by norm_num, hK₀, ⟨rfl, fun t ↦ ?_⟩, fun hlit ↦ ?_⟩
  · obtain rfl : t = 0 := Fin.ext (by omega)
    rw [quarticDissipativeFlow_def, hK₄, hK₁, hK₀', hr']; norm_num [T, ι]
  · have hfin1 : FiniteTempReformulation L 1 2 ι T := by
      simpa [FiniteTempReformulation, LiteralPaperFiniteTempReformulation] using hlit
    have hev1 := (multiStep_iff_reform L 1 2 zero_le_one (by norm_num) ι hK₀ T).mpr hfin1
    have hT1 : quarticDissipativeSol 1 0 1 2 2 = quarticDissipativeSol 1 0 1 2 1 := by
      have hs := hev1.2 0; rw [quarticDissipativeFlow_def, hK₄, hK₁, hK₀', hr'] at hs; simpa [T,
        ι] using hs
    have hanti := strictAntiOn_quarticDissipativeSol_of_gt zero_lt_one zero_lt_one 0
      (by rw [quarticDissipative_symm_witness.1]; norm_num : quarticDissipativePosRoot 1 0 1 < 2)
    have hlt := hanti (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num : (2 : ℝ) ∈ Ici 0)
      (by norm_num : (1 : ℝ) < 2)
    linarith

/-- Negation of the universal literal Proposition 3 equivalence. -/
theorem not_multiStepTempEvol_iff_literalPaperReformulation :
    ¬ (∀ (M : ℕ) (L : MultiPeriodLineThermalParams M) (Δ T₀ : ℝ)
        (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ),
        0 ≤ Δ → 0 ≤ T₀ → (∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t)) →
        (multiStepTempEvol L Δ T₀ ι T ↔ LiteralPaperFiniteTempReformulation L Δ T₀ ι T)) := by
  intro hall
  obtain ⟨L, T₀, ι, T, hT₀, hK₀, hev, hnot⟩ := prop3_literalPaperReformulation_counterexample
  exact hnot ((hall 1 L 2 T₀ ι T (by norm_num) hT₀ hK₀).mp hev)

end MultiPeriod

/-! ### 5. Transient and Steady-State Temperature Feasibility Sets -/

section FeasibilitySets

/-- Transient temperature feasibility set `\mathrm{Tmp}^{\mathrm{Trans}}` (`eq:trans_model`). -/
def TransientTempFeasible {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (Δ T₀ Tmax : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) : Prop :=
  FiniteTempReformulation L Δ T₀ ι T ∧ ∀ t : Fin M, T t.succ ≤ Tmax

@[simp] theorem transientTempFeasible_iff {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (Δ T₀ Tmax : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) :
    TransientTempFeasible L Δ T₀ Tmax ι T ↔
      FiniteTempReformulation L Δ T₀ ι T ∧ ∀ t : Fin M, T t.succ ≤ Tmax := by rfl

/-- Steady-state temperature feasibility set `\mathrm{Tmp}^{\mathrm{SS}}` (`eq:ss_model`). -/
def SteadyStateTempFeasible {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (T₀ Tmax : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) : Prop :=
  T 0 = T₀ ∧
    (∃ (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ : Fin M → ℝ),
      PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ∧ ∀ t : Fin M, T t.succ = s₁ t) ∧
    (∀ t : Fin M, T t.succ ≤ Tmax)

@[simp] theorem steadyStateTempFeasible_iff {M : ℕ} (L : MultiPeriodLineThermalParams M)
    (T₀ Tmax : ℝ) (ι : Fin M → ℝ) (T : Fin (M + 1) → ℝ) :
    SteadyStateTempFeasible L T₀ Tmax ι T ↔
      T 0 = T₀ ∧
        (∃ (K₀ K₁ : Fin M → ℝ) (K₄ : ℝ) (g₁ g₂ g₃ p q s₁ s₂ : Fin M → ℝ),
          PeriodRootSystem L ι K₀ K₁ K₄ g₁ g₂ g₃ p q s₁ s₂ ∧ ∀ t : Fin M, T t.succ = s₁ t) ∧
        (∀ t : Fin M, T t.succ ≤ Tmax) := by rfl

/-- Characterization of `SteadyStateTempFeasible` via `steadyStateTemp`. -/
theorem steadyStateTempFeasible_iff_steadyStateTemp {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (T₀ Tmax : ℝ) (ι : Fin M → ℝ)
    (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t)) (T : Fin (M + 1) → ℝ) :
    SteadyStateTempFeasible L T₀ Tmax ι T ↔
      T 0 = T₀ ∧
        ∀ t : Fin M, T t.succ = steadyStateTemp (L.periodParams t) (ι t) ∧ T t.succ ≤ Tmax := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, ⟨K₀, K₁, K₄, g₁, g₂, g₃, p, q, s₁, s₂, hsys, hT⟩, hmax⟩
    exact ⟨h0, fun t ↦ ⟨(hT t).trans (periodRootSystem_roots_eq hK₀ hsys t).1, hmax t⟩⟩
  · rintro ⟨h0, ht⟩
    obtain ⟨K₀, K₁, K₄, g₁, g₂, g₃, p, q, hsys⟩ := exists_periodRootSystem L ι hK₀
    exact ⟨h0, ⟨K₀, K₁, K₄, g₁, g₂, g₃, p, q, _, _, hsys, fun t ↦ (ht t).1⟩, fun t ↦ (ht t).2⟩

/-- Any steady-state admissible current profile yields a transiently feasible trajectory. -/
theorem steadyStateTempFeasible_yields_transientTempFeasible {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (Δ T₀ Tmax : ℝ) (hΔ : 0 ≤ Δ)
    (hT₀_nonneg : 0 ≤ T₀) (hT₀_max : T₀ ≤ Tmax)
    (ι : Fin M → ℝ) (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t))
    (T_ss : Fin (M + 1) → ℝ) (hss : SteadyStateTempFeasible L T₀ Tmax ι T_ss) :
    ∃ T_trans : Fin (M + 1) → ℝ, TransientTempFeasible L Δ T₀ Tmax ι T_trans := by
  have hss_char := ((steadyStateTempFeasible_iff_steadyStateTemp L T₀ Tmax ι hK₀ T_ss).mp hss).2
  let step : (t : Fin M) → ℝ → ℝ := fun t prev ↦
    quarticDissipativeFlow (L.periodParams t).K₄ (L.periodParams t).K₁
      (L.periodParams t).K₀' (L.periodParams t).r' Δ prev (ι t)
  let T_trans : Fin (M + 1) → ℝ := Fin.induction T₀ step
  have hT_bounds : ∀ i : Fin (M + 1), 0 ≤ T_trans i ∧ T_trans i ≤ Tmax := by
    refine Fin.induction ⟨hT₀_nonneg, hT₀_max⟩ fun t ⟨ih_nn, ih_max⟩ ↦ ?_
    change 0 ≤ step t (T_trans t.castSucc) ∧ step t (T_trans t.castSucc) ≤ Tmax
    have hneg := quarticDissipativeNegRoot_lt_of_nonneg (L.periodParams t).K₄_pos
      (hK₀ t) ih_nn (L.periodParams t).K₁
    have hs₁_le : quarticDissipativePosRoot (L.periodParams t).K₄ (L.periodParams t).K₁
        ((L.periodParams t).K₀ (ι t)) ≤ Tmax := by
      have h := hss_char t; rw [h.1, steadyStateTemp_def] at h; exact h.2
    refine ⟨?_, ?_⟩
    · dsimp only [step]; rw [quarticDissipativeFlow_def]
      exact sol_nonneg (L.periodParams t).K₄_pos (hK₀ t) (L.periodParams t).K₁ ih_nn hΔ
    · exact quarticDissipativeFlow_le_of_le_of_posRoot_le (L.periodParams t).K₄_pos
        (by simpa only [LineThermalParams.K₀_def] using hK₀ t) (L.periodParams t).K₁
        (by simpa only [LineThermalParams.K₀_def] using hneg) hΔ ih_max
        (by simpa only [LineThermalParams.K₀_def] using hs₁_le)
  have hev : multiStepTempEvol L Δ T₀ ι T_trans :=
    ⟨rfl, fun t ↦ Fin.induction_succ (motive := fun _ ↦ ℝ) T₀ step t⟩
  refine ⟨T_trans, (prop3_multiStepTempEvol_iff_finiteTempReformulation L Δ T₀ hΔ
    hT₀_nonneg ι hK₀ T_trans).mp hev, fun t ↦ (hT_bounds t.succ).2⟩

/-- Explicit non-vacuity witness on a 2-period line with strictly positive physical parameters. -/
theorem exists_nonvacuous_lineThermal_witness :
    ∃ (L : MultiPeriodLineThermalParams 2) (Δ T₀ Tmax : ℝ)
      (ι : Fin 2 → ℝ) (T_ss T_trans : Fin 3 → ℝ),
      0 < Δ ∧ 0 < T₀ ∧ T₀ ≤ Tmax ∧ (∀ t : Fin 2, 0 < ι t) ∧
      (∀ t : Fin 2, 0 < (L.periodParams t).K₀ (ι t)) ∧
      SteadyStateTempFeasible L T₀ Tmax ι T_ss ∧
      TransientTempFeasible L Δ T₀ Tmax ι T_trans := by
  let L : MultiPeriodLineThermalParams 2 :=
    { m := 1, c_p := 1, r := 1, D₀ := 1, eps := 1, sigma := 1 / Real.pi,
      T_a := fun _ ↦ 1, q_s := fun _ ↦ 4, k_c := fun _ ↦ 5, k_c0 := fun _ ↦ 0,
      hm := zero_lt_one, hc_p := zero_lt_one, hr := zero_lt_one,
      hD₀ := zero_lt_one, heps := zero_lt_one, hsigma := one_div_pos.mpr Real.pi_pos }
  let ι : Fin 2 → ℝ := fun _ ↦ 1; let T_ss : Fin 3 → ℝ := ![2, 1, 1]
  have hK₄ : ∀ t : Fin 2, (L.periodParams t).K₄ = 1 := fun t ↦ by
    rw [MultiPeriodLineThermalParams.periodParams_K₄]; dsimp [L]; field_simp [Real.pi_ne_zero]
  have hK₁ : ∀ t : Fin 2, (L.periodParams t).K₁ = 5 := fun t ↦ by
    rw [MultiPeriodLineThermalParams.periodParams_K₁]; norm_num [L]
  have hK₀ : ∀ t : Fin 2, (L.periodParams t).K₀ (ι t) = 6 := fun t ↦ by
    rw [MultiPeriodLineThermalParams.periodParams_K₀]
    have hpi : Real.pi * 1 * 1 * (1 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    dsimp [L, ι]; rw [one_pow, mul_one, hpi]; norm_num
  have hK₀_pos : ∀ t : Fin 2, 0 < (L.periodParams t).K₀ (ι t) := fun t ↦ by rw [hK₀ t]; norm_num
  have hss : SteadyStateTempFeasible L 2 2 ι T_ss := by
    refine (steadyStateTempFeasible_iff_steadyStateTemp L 2 2 ι hK₀_pos T_ss).mpr
      ⟨rfl, fun t ↦ ⟨?_, ?_⟩⟩
    · rw [steadyStateTemp_def, hK₄ t, hK₁ t, hK₀ t, quarticDissipative_asymm_pos_witness.1]
      fin_cases t <;> rfl
    · fin_cases t <;> norm_num [T_ss]
  obtain ⟨T_trans, htrans⟩ := steadyStateTempFeasible_yields_transientTempFeasible L 1 2 2
    zero_le_one (by norm_num) le_rfl ι hK₀_pos T_ss hss
  exact ⟨L, 1, 2, 2, ι, T_ss, T_trans, zero_lt_one, by norm_num, le_rfl,
    fun _ ↦ zero_lt_one, hK₀_pos, hss, htrans⟩

end FeasibilitySets

end Papers.arxiv_2510_10832

end

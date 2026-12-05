module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2510_06571.Defs
public import Papers.arxiv_2510_06571.MovingDomainCalculus
public import Papers.arxiv_2510_06571.MovingDomainInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Order Moving Boundary Dynamics and Safety Analysis (Section VI)

Formalizes Section VI (`HighOrder_2.tex`, Eqs. (54)–(70)) of Koga and Krstic (`arXiv:2510.06571`):

- Exponential control barrier function (CBF) chain $h_1(t) = \dot{s}(t)$,
  $h_2(t) = \varepsilon_1 \ddot{s}(t) + \dot{s}(t)$ (Eqs. (54)–(56)), equivalence with the
  third-order moving-boundary ODE
  $\varepsilon_1 \varepsilon_2 \dddot{s}(t) + (\varepsilon_1 + \varepsilon_2) \ddot{s}(t) =
  -\dot{s}(t) - \beta T_x(s(t), t)$ (Eq. (57)), and special-case reductions to first-order
  ($\varepsilon_1 = \varepsilon_2 = 0$) and second-order
  ($\varepsilon_1 = 0$ or $\varepsilon_2 = 0$) Stefan dynamics.
- $3 \times 3$ state-space matrices $(A, B, K)$ (Eqs. (58)–(60)) and equivalence with the explicit
  control law $q_{\mathrm{c}}(t)$ (Eq. (61)).
- Assumptions 5–8 (`ass:a0`, `ass:third-gain12`, `ass:third-setpoint`, `ass:third-gain3`),
  including an explicit counterexample (`thirdOrder_literal_assumptions_counterexample`) showing
  that the literal gain bound $\overline{c}_3$ printed in Eq. (65) omits the $-c_2 \varepsilon_1
  \varepsilon_2 a_0$ term needed for $q_{\mathrm{c}}(0) > 0$, together with the sharp repaired
  **Proposition 2** (`ClosedLoopThirdOrderSol.safety_and_positivity`).
- $3 \times 3$ coupling matrix factorization $S = A^\top K K^\top A = \frac{1}{\beta^2}
  \mathrm{diag}(0, \Gamma)$ (Eqs. (68)–(70)) and vanishing at $c_1 = c_2 = c_3$.
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open MeasureTheory Set Filter Topology Matrix

/-! ### 1. Exponential CBF Chain and Third-Order Moving-Boundary ODE (Eqs. (54)–(57)) -/

/-- First exponential CBF $h_1(t) = \dot{s}(t)$ (`HighOrder_2.tex`, Eq. (54)). -/
def thirdOrderCbfH1 (sDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  sDot t

/-- Second exponential CBF $h_2(t) = \varepsilon_1 \ddot{s}(t) + \dot{s}(t)$ solving
$\varepsilon_1 \dot{h}_1(t) = -h_1(t) + h_2(t)$ (`HighOrder_2.tex`, Eq. (55)). -/
def thirdOrderCbfH2 (p : ThirdOrderStefanParams) (sDot sDDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.ε₁ * sDDot t + sDot t

/-- Time derivative $\dot{h}_2(t) = \varepsilon_1 \dddot{s}(t) + \ddot{s}(t)$. -/
def thirdOrderCbfH2Dot (p : ThirdOrderStefanParams) (sDDot sDDDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.ε₁ * sDDDot t + sDDot t

/-- Equivalence between the exponential CBF chain (Eqs. (55)–(56)) and the third-order
moving-boundary ODE (Eq. (57)):
$\varepsilon_1 \varepsilon_2 \dddot{s}(t) + (\varepsilon_1 + \varepsilon_2) \ddot{s}(t) =
-\dot{s}(t) - \beta T_x(s(t), t)$. -/
theorem thirdOrderCbfChain_iff_ode3 (p : ThirdOrderStefanParams) (sDot sDDot sDDDot : ℝ → ℝ)
    (Txs t : ℝ) :
    (p.ε₁ * sDDot t = -thirdOrderCbfH1 sDot t + thirdOrderCbfH2 p sDot sDDot t ∧
      p.ε₂ * thirdOrderCbfH2Dot p sDDot sDDDot t =
        -thirdOrderCbfH2 p sDot sDDot t - p.β * Txs) ↔
      p.ε₁ * p.ε₂ * sDDDot t + (p.ε₁ + p.ε₂) * sDDot t = -sDot t - p.β * Txs := by
  dsimp [thirdOrderCbfH1, thirdOrderCbfH2, thirdOrderCbfH2Dot]
  constructor
  · rintro ⟨_, h2⟩
    linear_combination h2
  · intro hode
    refine ⟨by ring, ?_⟩
    linear_combination hode

/-- Special-case reduction (`HighOrder_2.tex`, p. 4): when $\varepsilon_1 = \varepsilon_2 = 0$,
Eq. (57) reduces to the classical first-order Stefan condition
$\dot{s}(t) = -\beta T_x(s(t), t)$. -/
theorem thirdOrderOde_reduction_firstOrder {ε₁ ε₂ β sDot sDDot sDDDot Txs : ℝ}
    (hε₁ : ε₁ = 0) (hε₂ : ε₂ = 0)
    (hode : ε₁ * ε₂ * sDDDot + (ε₁ + ε₂) * sDDot = -sDot - β * Txs) :
    sDot = -β * Txs := by
  rw [hε₁, hε₂] at hode
  linarith

/-- Special-case reduction (`HighOrder_2.tex`, p. 4): when $\varepsilon_1 = 0$, Eq. (57) reduces
to the second-order moving-boundary dynamics $\varepsilon_2 \ddot{s}(t) =
-\dot{s}(t) - \beta T_x(s(t), t)$. -/
theorem thirdOrderOde_reduction_secondOrder_left {ε₁ ε₂ β sDot sDDot sDDDot Txs : ℝ}
    (hε₁ : ε₁ = 0)
    (hode : ε₁ * ε₂ * sDDDot + (ε₁ + ε₂) * sDDot = -sDot - β * Txs) :
    ε₂ * sDDot = -sDot - β * Txs := by
  rw [hε₁] at hode
  linarith

/-- Special-case reduction (`HighOrder_2.tex`, p. 4): when $\varepsilon_2 = 0$, Eq. (57) reduces
to the second-order moving-boundary dynamics $\varepsilon_1 \ddot{s}(t) =
-\dot{s}(t) - \beta T_x(s(t), t)$. -/
theorem thirdOrderOde_reduction_secondOrder_right {ε₁ ε₂ β sDot sDDot sDDDot Txs : ℝ}
    (hε₂ : ε₂ = 0)
    (hode : ε₁ * ε₂ * sDDDot + (ε₁ + ε₂) * sDDot = -sDot - β * Txs) :
    ε₁ * sDDot = -sDot - β * Txs := by
  rw [hε₂] at hode
  linarith

/-! ### 2. $3 \times 3$ State-Space Representation and Control Law (Eqs. (58)–(61)) -/

/-- Third-order moving-boundary reference error state
$X(t) = [s(t) - s_{\mathrm{r}},\, \dot{s}(t),\, \ddot{s}(t)]^\top \in \mathbb{R}^3$. -/
def refErrorState3 (s_r : ℝ) (s sDot sDDot : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![s t - s_r, sDot t, sDDot t]

/-- Third-order plant matrix $A \in \mathbb{R}^{3 \times 3}$ (`HighOrder_2.tex`, Eq. (58)). -/
noncomputable def plantMat3 (p : ThirdOrderStefanParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     0, 0, 1;
     0, -p.ε₁⁻¹ * p.ε₂⁻¹, -(p.ε₁⁻¹ + p.ε₂⁻¹)]

/-- Third-order input vector $B = [0,\, 0,\, -\varepsilon_1^{-1} \varepsilon_2^{-1} \beta]^\top$
(`HighOrder_2.tex`, Eq. (59)). -/
noncomputable def inputVec3 (p : ThirdOrderStefanParams) : Fin 3 → ℝ :=
  ![0, 0, -p.ε₁⁻¹ * p.ε₂⁻¹ * p.β]

/-- Third-order state feedback gain vector
$K = \frac{1}{\beta}[c_1,\, (\varepsilon_1 + \varepsilon_2) c_2,\,
\varepsilon_1 \varepsilon_2 c_3]^\top$ (`HighOrder_2.tex`, Eq. (60)). -/
noncomputable def gainVec3 (p : ThirdOrderStefanParams) (c₁ c₂ c₃ : ℝ) : Fin 3 → ℝ :=
  ![c₁ / p.β, (p.ε₁ + p.ε₂) * c₂ / p.β, p.ε₁ * p.ε₂ * c₃ / p.β]

/-- Equivalence between `thirdOrderFeedbackHeatFlux` (Eq. (61)) and the backstepping boundary
law $-\frac{k c_3}{\alpha}\int_0^{s(t)}(T(x,t) - T_{\mathrm{m}})\,dx - k K^\top X(t)$. -/
theorem thirdOrderFeedbackHeatFlux_eq_gainVec3 (p : ThirdOrderStefanParams) (s_r c₁ c₂ c₃ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot sDDot : ℝ → ℝ) (t : ℝ) :
    thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ T s sDot sDDot t =
      -(p.k * c₃ / p.α) * (∫ x in (0 : ℝ)..(s t), (T x t - p.T_m)) -
        p.k * (gainVec3 p c₁ c₂ c₃ ⬝ᵥ refErrorState3 s_r s sDot sDDot t) := by
  simp only [thirdOrderFeedbackHeatFlux_def, gainVec3, refErrorState3, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hβ : p.β ≠ 0 := p.hβ.ne'
  field_simp [hβ]

/-- State-space derivative $\dot{X}(t) = A X(t) + B T_x(s(t), t)$ for any closed-loop third-order
classical solution at $t > 0$. -/
theorem ClosedLoopThirdOrderSol.refErrorState3_hasDerivAt {p : ThirdOrderStefanParams}
    {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ}
    (sol : ClosedLoopThirdOrderSol p cfg s_r c₁ c₂ c₃) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (refErrorState3 s_r sol.s sol.sDot sol.sDDot)
      (plantMat3 p *ᵥ refErrorState3 s_r sol.s sol.sDot sol.sDDot t +
        sol.Tx (sol.s t) t • inputVec3 p) t := by
  have hX_pi : HasFDerivAt (fun r i ↦ refErrorState3 s_r sol.s sol.sDot sol.sDDot r i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
        ((plantMat3 p *ᵥ refErrorState3 s_r sol.s sol.sDot sol.sDDot t +
          sol.Tx (sol.s t) t • inputVec3 p) i)) t := by
    refine hasFDerivAt_pi.mpr ?_
    intro i
    fin_cases i
    · simpa [refErrorState3, plantMat3, inputVec3, mulVec, Fin.sum_univ_three] using
        ((sol.hs_deriv t ht).sub_const s_r).hasFDerivAt
    · simpa [refErrorState3, plantMat3, inputVec3, mulVec, Fin.sum_univ_three] using
        (sol.hsDot_deriv t ht).hasFDerivAt
    · refine (sol.hsDDot_deriv t ht).hasFDerivAt.congr_fderiv ?_
      ext
      simp only [ContinuousLinearMap.toSpanSingleton_apply,
        Pi.add_apply, Pi.smul_apply, plantMat3, inputVec3, refErrorState3, mulVec,
        dotProduct, Fin.sum_univ_three, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
      have hode := sol.hode3 t ht
      have hε₁ : p.ε₁ ≠ 0 := p.hε₁.ne'
      have hε₂ : p.ε₂ ≠ 0 := p.hε₂.ne'
      have hdddot : sol.sDDDot t =
          (-p.ε₁⁻¹ * p.ε₂⁻¹) * sol.sDot t + (-(p.ε₁⁻¹ + p.ε₂⁻¹)) * sol.sDDot t +
            sol.Tx (sol.s t) t * (-p.ε₁⁻¹ * p.ε₂⁻¹ * p.β) := by
        field_simp [hε₁, hε₂] at hode ⊢
        linarith
      rw [hdddot]
      ring
  refine hasDerivAt_iff_hasFDerivAt.mpr (hX_pi.congr_fderiv ?_)
  ext
  simp

/-! ### 3. Assumptions 5–8 and Counterexample to Literal Eq. (65) -/

/-- **Assumption 5 (`ass:a0`)**: $a_0 \ge -v_0 / \varepsilon_1$, equivalently
$h_2(0) = \varepsilon_1 a_0 + v_0 \ge 0$ (`HighOrder_2.tex`, p. 4). -/
def IsValidThirdOrderAccel (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig) : Prop :=
  -cfg.v₀ / p.ε₁ ≤ cfg.a₀

@[simp]
theorem isValidThirdOrderAccel_iff (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig) :
    IsValidThirdOrderAccel p cfg ↔ -cfg.v₀ / p.ε₁ ≤ cfg.a₀ :=
  Iff.rfl

/-- Equivalence between Assumption 5 (`ass:a0`) and $h_2(0) = \varepsilon_1 a_0 + v_0 \ge 0$. -/
theorem isValidThirdOrderAccel_iff_h2_nonneg (p : ThirdOrderStefanParams)
    (cfg : ThirdOrderInitialConfig) :
    IsValidThirdOrderAccel p cfg ↔ 0 ≤ p.ε₁ * cfg.a₀ + cfg.v₀ := by
  dsimp [IsValidThirdOrderAccel]
  rw [div_le_iff₀ p.hε₁]
  constructor <;> intro h <;> linarith

/-- **Assumption 6 (`ass:third-gain12`)**: $0 < c_1 \le c_2$ (`HighOrder_2.tex`, p. 4). -/
def IsValidThirdOrderGain12 (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂

@[simp]
theorem isValidThirdOrderGain12_iff (c₁ c₂ : ℝ) :
    IsValidThirdOrderGain12 c₁ c₂ ↔ 0 < c₁ ∧ c₁ ≤ c₂ :=
  Iff.rfl

/-- Third-order setpoint lower bound $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0, c_1, c_2)$
(`HighOrder_2.tex`, Eq. (63) with $\varepsilon \mapsto \varepsilon_1 + \varepsilon_2$). -/
noncomputable def setpointLowerBoundThirdOrder (p : ThirdOrderStefanParams)
    (cfg : ThirdOrderInitialConfig) (c₁ c₂ : ℝ) : ℝ :=
  cfg.s₀ + (c₂ / c₁) * ((p.ε₁ + p.ε₂) * cfg.v₀ +
    (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)))

/-- Under Assumptions 1, 2, and 6, $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0, c_1, c_2) \ge s_0$. -/
theorem setpointLowerBoundThirdOrder_ge_s₀ {p : ThirdOrderStefanParams}
    {cfg : ThirdOrderInitialConfig} {c₁ c₂ : ℝ}
    (hinit : IsAdmissibleStefanInitial p.toSecondOrder cfg.toSecondOrder)
    (hv₀ : IsNonnegInitialVelocity cfg.toSecondOrder) (hc₁₂ : IsValidThirdOrderGain12 c₁ c₂) :
    cfg.s₀ ≤ setpointLowerBoundThirdOrder p cfg c₁ c₂ := by
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m) :=
    intervalIntegral.integral_nonneg hinit.1.le fun x hx ↦
      sub_nonneg.mpr (hinit.2.2.2.1 x hx)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁₂.1 hc₁₂.2
  dsimp [setpointLowerBoundThirdOrder]
  have hε : 0 < p.ε₁ + p.ε₂ := add_pos p.hε₁ p.hε₂
  have hratio : 0 < c₂ / c₁ := div_pos hc₂_pos hc₁₂.1
  have hba : 0 < p.β / p.α := div_pos p.hβ p.hα
  have hterm : 0 ≤ (c₂ / c₁) * ((p.ε₁ + p.ε₂) * cfg.v₀ +
      (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m))) := by
    have : 0 ≤ cfg.v₀ := hv₀
    positivity
  linarith

/-- **Assumption 7 (`ass:third-setpoint`, Eq. (62))**:
$s_{\mathrm{r}} > \underline{s}_{\mathrm{r}}(s_0, v_0, T_0, c_1, c_2)$. -/
def IsValidSetpointThirdOrder (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig)
    (s_r c₁ c₂ : ℝ) : Prop :=
  setpointLowerBoundThirdOrder p cfg c₁ c₂ < s_r

/-- Literal upper bound $\overline{c}_3$ printed in Eq. (65) of `HighOrder_2.tex` (which omits
$-c_2 \varepsilon_1 \varepsilon_2 a_0$ in the numerator). -/
noncomputable def literalThirdOrderGain3UpperBound (p : ThirdOrderStefanParams)
    (cfg : ThirdOrderInitialConfig) (s_r c₁ c₂ : ℝ) : ℝ :=
  (c₁ * (s_r - setpointLowerBoundThirdOrder p cfg c₁ c₂)) /
    (p.ε₁ * p.ε₂ * cfg.a₀ + (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)))

/-- Literal gain condition Eq. (64) using `literalThirdOrderGain3UpperBound` (Eq. (65)). -/
def IsLiteralSafeGain3 (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig)
    (s_r c₁ c₂ c₃ : ℝ) : Prop :=
  c₂ ≤ c₃ ∧
    c₃ ≤ c₂ + min ((p.ε₁ / p.ε₂) * (c₂ - c₁))
      (min (literalThirdOrderGain3UpperBound p cfg s_r c₁ c₂) ((p.ε₂ / p.ε₁) * c₂))

/-- Counterexample to the literal statement of Proposition 2 (`HighOrder_2.tex`, Eqs. (64)–(65)):
there exist physical parameters `p`, an admissible initial configuration `cfg` satisfying
Assumptions 1, 2, and 5, gains `(c₁, c₂, c₃)` and setpoint `s_r` satisfying Assumptions 6, 7,
and the literal inequality Eq. (64)–(65), for which $q_{\mathrm{c}}(0) = -9 < 0$, violating
$q_{\mathrm{c}}(t) \ge 0$ at $t = 0$. -/
theorem thirdOrder_literal_assumptions_counterexample :
    ∃ (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig) (s_r c₁ c₂ c₃ : ℝ),
      IsAdmissibleStefanInitial p.toSecondOrder cfg.toSecondOrder ∧
      IsNonnegInitialVelocity cfg.toSecondOrder ∧
      IsValidThirdOrderAccel p cfg ∧
      IsValidThirdOrderGain12 c₁ c₂ ∧
      IsValidSetpointThirdOrder p cfg s_r c₁ c₂ ∧
      IsLiteralSafeGain3 p cfg s_r c₁ c₂ c₃ ∧
      ∀ (T : ℝ → ℝ → ℝ) (s sDot sDDot : ℝ → ℝ),
        s 0 = cfg.s₀ → sDot 0 = cfg.v₀ → sDDot 0 = cfg.a₀ →
        (∀ x ∈ Icc 0 cfg.s₀, T x 0 = cfg.T₀ x) →
        thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ T s sDot sDDot 0 < 0 := by
  let p : ThirdOrderStefanParams := {
    L := 10, α := 1, k := 1, β := 1, ε₁ := 1, ε₂ := 1, T_m := 0
    hL := by norm_num, hα := by norm_num, hk := by norm_num
    hβ := by norm_num, hε₁ := by norm_num, hε₂ := by norm_num
  }
  let cfg : ThirdOrderInitialConfig := {
    s₀ := 1, v₀ := 0, a₀ := 10, T₀ := fun _ ↦ 0
  }
  refine ⟨p, cfg, 2, 1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ThirdOrderStefanParams.toSecondOrder_def, ThirdOrderInitialConfig.toSecondOrder_def]
    refine ⟨by norm_num [cfg], by norm_num [p, cfg], contDiffOn_const,
      fun _ _ ↦ by norm_num [p, cfg], rfl⟩
  · simp only [isNonnegInitialVelocity_iff, ThirdOrderInitialConfig.toSecondOrder_def]
    norm_num [cfg]
  · norm_num [IsValidThirdOrderAccel, p, cfg]
  · norm_num [IsValidThirdOrderGain12]
  · simp [IsValidSetpointThirdOrder, setpointLowerBoundThirdOrder, p, cfg]
  · simp only [IsLiteralSafeGain3, literalThirdOrderGain3UpperBound,
      setpointLowerBoundThirdOrder, p, cfg]
    norm_num
  · intro T s sDot sDDot hs0 hv0 ha0 hT0
    have hint0 : (∫ x in (0 : ℝ)..(s 0), (T x 0 - p.T_m)) = 0 := by
      rw [hs0]
      have hcongr : (∫ x in (0 : ℝ)..cfg.s₀, (T x 0 - p.T_m)) =
          ∫ x in (0 : ℝ)..cfg.s₀, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by norm_num [cfg] : (0 : ℝ) ≤ cfg.s₀)] at hx
          rw [hT0 x hx]; simp [p, cfg]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [thirdOrderFeedbackHeatFlux_def, hint0, hs0, hv0, ha0]
    norm_num [p, cfg]

/-- Corrected upper bound $\overline{c}_3^{\,\mathrm{corr}}$ obtained from evaluating the
third-order feedback law Eq. (61) at $t = 0$ ($q_{\mathrm{c}}(0) > 0$), restoring
$-c_2 \varepsilon_1 \varepsilon_2 a_0$ in the numerator of Eq. (65). -/
noncomputable def correctedThirdOrderGain3UpperBound (p : ThirdOrderStefanParams)
    (cfg : ThirdOrderInitialConfig) (s_r c₁ c₂ : ℝ) : ℝ :=
  (c₁ * (s_r - setpointLowerBoundThirdOrder p cfg c₁ c₂) - c₂ * p.ε₁ * p.ε₂ * cfg.a₀) /
    (p.ε₁ * p.ε₂ * cfg.a₀ + (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)))

/-- Repaired **Assumption 8 (`ass:third-gain3`)**: $c_2 \le c_3$, the CBF-chain slope bounds
$\varepsilon_2 c_3 \le (\varepsilon_1 + \varepsilon_2) c_2 - \varepsilon_1 c_1$ and
$\varepsilon_1 c_3 \le (\varepsilon_1 + \varepsilon_2) c_2$, and the strict initial positivity
condition $q_{\mathrm{c}}(0) > 0$. -/
def IsSafeGainThirdOrder (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig)
    (s_r c₁ c₂ c₃ : ℝ) : Prop :=
  c₂ ≤ c₃ ∧
    p.ε₂ * c₃ ≤ (p.ε₁ + p.ε₂) * c₂ - p.ε₁ * c₁ ∧
    p.ε₁ * c₃ ≤ (p.ε₁ + p.ε₂) * c₂ ∧
    c₃ * (p.ε₁ * p.ε₂ * cfg.a₀ + (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m))) <
      c₁ * (s_r - cfg.s₀) - c₂ * (p.ε₁ + p.ε₂) * cfg.v₀

/-- Equivalence between the initial positivity inequality in `IsSafeGainThirdOrder` and the
corrected upper bound $c_3 < c_2 + \overline{c}_3^{\,\mathrm{corr}}$ whenever the denominator
$D_0 = \varepsilon_1 \varepsilon_2 a_0 + \frac{\beta}{\alpha} \int_0^{s_0}(T_0 - T_{\mathrm{m}})\,dx
> 0$. -/
theorem safeGainThirdOrder_init_iff_corrected_bound {p : ThirdOrderStefanParams}
    {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁)
    (hden : 0 < p.ε₁ * p.ε₂ * cfg.a₀ +
      (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m))) :
    c₃ * (p.ε₁ * p.ε₂ * cfg.a₀ + (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m))) <
      c₁ * (s_r - cfg.s₀) - c₂ * (p.ε₁ + p.ε₂) * cfg.v₀ ↔
      c₃ < c₂ + correctedThirdOrderGain3UpperBound p cfg s_r c₁ c₂ := by
  dsimp [correctedThirdOrderGain3UpperBound, setpointLowerBoundThirdOrder]
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hden]
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hid : c₁ * (s_r - (cfg.s₀ + c₂ / c₁ * ((p.ε₁ + p.ε₂) * cfg.v₀ +
      p.β / p.α * ∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)))) -
      c₂ * p.ε₁ * p.ε₂ * cfg.a₀ =
      c₁ * (s_r - cfg.s₀) - c₂ * (p.ε₁ + p.ε₂) * cfg.v₀ -
        c₂ * (p.ε₁ * p.ε₂ * cfg.a₀ +
          (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m))) := by
    field_simp [hc₁_ne]; ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-! ### 4. Repaired Proposition 2: Safety and Control Positivity (`HighOrder_2.tex`, Section VI) -/

/-- Strict initial positivity $q_{\mathrm{c}}(0) > 0$ for any closed-loop third-order solution
satisfying `IsSafeGainThirdOrder`. -/
theorem ClosedLoopThirdOrderSol.thirdOrderFeedbackHeatFlux_zero_pos
    {p : ThirdOrderStefanParams} {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ}
    (hs₀ : 0 ≤ cfg.s₀) (hsafe : IsSafeGainThirdOrder p cfg s_r c₁ c₂ c₃)
    (sol : ClosedLoopThirdOrderSol p cfg s_r c₁ c₂ c₃) :
    0 < thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot 0 := by
  rw [thirdOrderFeedbackHeatFlux_def, sol.hic_s, sol.hic_sDot, sol.hic_sDDot]
  have hint_eq : (∫ x in (0 : ℝ)..cfg.s₀, (sol.T x 0 - p.T_m)) =
      ∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hs₀] at hx
      rw [sol.hic_T x hx]
  rw [hint_eq]
  have hα : p.α ≠ 0 := p.hα.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hid : -(p.k * c₃ / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)) -
      (p.k / p.β) * (c₁ * (cfg.s₀ - s_r) + c₂ * (p.ε₁ + p.ε₂) * cfg.v₀ +
        c₃ * p.ε₁ * p.ε₂ * cfg.a₀) =
      (p.k / p.β) * ((c₁ * (s_r - cfg.s₀) - c₂ * (p.ε₁ + p.ε₂) * cfg.v₀) -
        c₃ * (p.ε₁ * p.ε₂ * cfg.a₀ +
          (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)))) := by
    field_simp [hα, hβ]; ring
  rw [hid]
  exact mul_pos (div_pos p.hk p.hβ) (sub_pos.mpr hsafe.2.2.2)

/-- Exact time derivative identity for the third-order backstepping control law (`HighOrder_2.tex`,
line 98):
$\dot{q}_{\mathrm{c}}(t) = -c_3 q_{\mathrm{c}}(t) + \frac{k}{\beta}\left((c_3 - c_1)\dot{s}(t) +
(\varepsilon_1 + \varepsilon_2)(c_3 - c_2)\ddot{s}(t)\right)$. -/
theorem ClosedLoopThirdOrderSol.thirdOrderFeedbackHeatFlux_hasDerivAt
    {p : ThirdOrderStefanParams} {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ}
    (sol : ClosedLoopThirdOrderSol p cfg s_r c₁ c₂ c₃) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot)
      (-c₃ * thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot t +
        (p.k / p.β) * ((c₃ - c₁) * sol.sDot t +
          (p.ε₁ + p.ε₂) * (c₃ - c₂) * sol.sDDot t)) t := by
  obtain ⟨t₁, t₂, ht₁_pos, ht₁, ht₂⟩ : ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t ∧ t < t₂ :=
    ⟨t / 2, t + 1, half_pos ht, half_lt_self ht, lt_add_one t⟩
  have hD_sub : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ⊆
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
    fun q hq ↦ ⟨ht₁_pos.trans_le hq.1.1, hq.2⟩
  have hs_cont : ContinuousOn sol.s (Icc t₁ t₂) := fun r hr ↦
    (sol.hs_deriv r (ht₁_pos.trans_le hr.1)).continuousAt.continuousWithinAt
  have hd_int := hasDerivAt_integral_upper_moving
    (F := fun x r ↦ sol.T x r - p.T_m)
    (Ft := fun x r ↦ sol.Tt x r)
    ht₁ ht₂ hs_cont
    (fun r hr ↦ sol.hs_pos r (ht₁_pos.trans_le hr.1).le)
    ((sol.hT_cont.sub continuousOn_const).mono fun q hq ↦ ⟨(ht₁_pos.trans_le hq.1.1).le, hq.2⟩)
    (sol.hTt_cont.mono hD_sub)
    (fun x r hr hx ↦ (sol.hT_dt r (ht₁_pos.trans hr.1) x hx).sub_const p.T_m)
    (sol.hs_deriv t ht)
  rw [sol.hbc_right t ht.le, sub_self, zero_mul, zero_add] at hd_int
  have hst_pos : 0 < sol.s t := sol.hs_pos t ht.le
  have hTx_cont_sl : ContinuousOn (fun x ↦ sol.Tx x t) (Icc 0 (sol.s t)) :=
    sol.hTx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht.le, hx⟩
  have hTxx_cont_sl : ContinuousOn (fun x ↦ sol.Txx x t) (Icc 0 (sol.s t)) :=
    sol.hTxx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht, hx⟩
  have hTt_cont_sl : ContinuousOn (fun x ↦ sol.Tt x t) (Icc 0 (sol.s t)) :=
    sol.hTt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht, hx⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst_pos.le
    hTx_cont_sl (fun x hx ↦ sol.hTx_dx t ht x hx)
    (hTxx_cont_sl.mono (uIcc_of_le hst_pos.le).subset).intervalIntegrable
  have hint_Tt : (∫ x in (0 : ℝ)..(sol.s t), sol.Tt x t) =
      p.α * (sol.Tx (sol.s t) t - sol.Tx 0 t) := by
    have heq_Ioo : EqOn (fun x ↦ sol.Tt x t) (fun x ↦ p.α * sol.Txx x t) (Ioo 0 (sol.s t)) :=
      fun x hx ↦ sol.hpde t ht x hx
    have heq_Icc : EqOn (fun x ↦ sol.Tt x t) (fun x ↦ p.α * sol.Txx x t) (Icc 0 (sol.s t)) := by
      intro x hx
      have hne : NeBot (𝓝[Ioo 0 (sol.s t)] x) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hst_pos.ne]
        exact hx
      have hsub : Ioo 0 (sol.s t) ⊆ Icc 0 (sol.s t) := Ioo_subset_Icc_self
      have h1 : Tendsto (fun y ↦ sol.Tt y t) (𝓝[Ioo 0 (sol.s t)] x) (𝓝 (sol.Tt x t)) :=
        (hTt_cont_sl x hx).mono_left (nhdsWithin_mono x hsub)
      have h2 : Tendsto (fun y ↦ sol.Tt y t) (𝓝[Ioo 0 (sol.s t)] x) (𝓝 (p.α * sol.Txx x t)) :=
        (((continuousOn_const.mul hTxx_cont_sl) x hx).mono_left
          (nhdsWithin_mono x hsub)).congr'
            (eventually_nhdsWithin_of_forall fun y hy ↦ (heq_Ioo hy).symm)
      exact tendsto_nhds_unique h1 h2
    have hcongr : (∫ x in (0 : ℝ)..(sol.s t), sol.Tt x t) =
        ∫ x in (0 : ℝ)..(sol.s t), p.α * sol.Txx x t :=
      intervalIntegral.integral_congr fun x hx ↦ heq_Icc (uIcc_of_le hst_pos.le ▸ hx)
    rw [hcongr, intervalIntegral.integral_const_mul, hftc]
  rw [hint_Tt] at hd_int
  have hlin_deriv : HasDerivAt
      (fun r ↦ c₁ * (sol.s r - s_r) + c₂ * (p.ε₁ + p.ε₂) * sol.sDot r +
        c₃ * p.ε₁ * p.ε₂ * sol.sDDot r)
      (c₁ * sol.sDot t + c₂ * (p.ε₁ + p.ε₂) * sol.sDDot t +
        c₃ * p.ε₁ * p.ε₂ * sol.sDDDot t) t := by
    have h1 := ((sol.hs_deriv t ht).sub_const s_r).const_mul c₁
    have h2 := (sol.hsDot_deriv t ht).const_mul (c₂ * (p.ε₁ + p.ε₂))
    have h3 := (sol.hsDDot_deriv t ht).const_mul (c₃ * p.ε₁ * p.ε₂)
    exact (h1.add h2).add h3
  have hd_qc := (hd_int.const_mul (-(p.k * c₃ / p.α))).sub (hlin_deriv.const_mul (p.k / p.β))
  refine hd_qc.congr_deriv ?_
  have hbc0 : -p.k * sol.Tx 0 t =
      thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot t :=
    sol.hbc_left t ht
  have hode3 : p.ε₁ * p.ε₂ * sol.sDDDot t + (p.ε₁ + p.ε₂) * sol.sDDot t =
      -sol.sDot t - p.β * sol.Tx (sol.s t) t :=
    sol.hode3 t ht
  have hα : p.α ≠ 0 := p.hα.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have halg : -(p.k * c₃ / p.α) * (p.α * (sol.Tx (sol.s t) t - sol.Tx 0 t)) -
      (p.k / p.β) * (c₁ * sol.sDot t + c₂ * (p.ε₁ + p.ε₂) * sol.sDDot t +
        c₃ * p.ε₁ * p.ε₂ * sol.sDDDot t) =
      -c₃ * (-p.k * sol.Tx 0 t) +
        (p.k / p.β) * ((c₃ - c₁) * sol.sDot t +
          (p.ε₁ + p.ε₂) * (c₃ - c₂) * sol.sDDot t) -
        (p.k * c₃ / p.β) * (p.ε₁ * p.ε₂ * sol.sDDDot t + (p.ε₁ + p.ε₂) * sol.sDDot t +
          sol.sDot t + p.β * sol.Tx (sol.s t) t) := by
    field_simp [hα, hβ]; ring
  rw [halg, hbc0]
  have hode_zero : p.ε₁ * p.ε₂ * sol.sDDDot t + (p.ε₁ + p.ε₂) * sol.sDDot t +
      sol.sDot t + p.β * sol.Tx (sol.s t) t = 0 := by linarith
  rw [hode_zero, mul_zero, sub_zero]

/-- Continuity of $t \mapsto q_{\mathrm{c}}(t)$ on $[0, \infty)$. -/
theorem ClosedLoopThirdOrderSol.thirdOrderFeedbackHeatFlux_continuousOn
    {p : ThirdOrderStefanParams} {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ}
    (sol : ClosedLoopThirdOrderSol p cfg s_r c₁ c₂ c₃) :
    ContinuousOn (thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot)
      (Ici 0) := by
  have hs_cont : ContinuousOn sol.s (Ici 0) := fun t ht ↦
    (sol.hs_deriv_Ici t ht).continuousWithinAt
  have hsDot_cont : ContinuousOn sol.sDot (Ici 0) := fun t ht ↦
    (sol.hsDot_deriv_Ici t ht).continuousWithinAt
  have hsDDot_cont : ContinuousOn sol.sDDot (Ici 0) := fun t ht ↦
    (sol.hsDDot_deriv_Ici t ht).continuousWithinAt
  have hint_cont : ContinuousOn (fun r ↦ ∫ x in (0 : ℝ)..(sol.s r), (sol.T x r - p.T_m))
      (Ici 0) := by
    intro t₀ ht₀
    let t₂ : ℝ := t₀ + 1
    have ht₂ : (0 : ℝ) ≤ t₂ := add_nonneg ht₀ zero_le_one
    have hD_sub : {q : ℝ × ℝ | q.2 ∈ Icc 0 t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ⊆
        {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨hq.1.1, hq.2⟩
    have hF_cont : ContinuousOn (Function.uncurry fun x r ↦ sol.T x r - p.T_m)
        {q : ℝ × ℝ | q.2 ∈ Icc 0 t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      (sol.hT_cont.sub continuousOn_const).mono hD_sub
    have hint_t₂ := (continuousOn_moving_upper_integral ht₂
      (hs_cont.mono fun (_ : ℝ) (hr : _ ∈ Icc 0 t₂) ↦ hr.1)
      (fun r hr ↦ sol.hs_pos r hr.1) hF_cont).1
    have hmem : Icc 0 t₂ ∈ 𝓝[Ici 0] t₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t₀)))
        fun _ hx ↦ ⟨hx.1, hx.2.le⟩
    exact (hint_t₂ t₀ ⟨ht₀, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin hmem
  have hdef : thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot =
      fun r ↦ -(p.k * c₃ / p.α) * (∫ x in (0 : ℝ)..(sol.s r), (sol.T x r - p.T_m)) -
        (p.k / p.β) * (c₁ * (sol.s r - s_r) + c₂ * (p.ε₁ + p.ε₂) * sol.sDot r +
          c₃ * p.ε₁ * p.ε₂ * sol.sDDot r) :=
    funext fun r ↦ thirdOrderFeedbackHeatFlux_def p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot r
  rw [hdef]
  exact (continuousOn_const.mul hint_cont).sub
    (continuousOn_const.mul (((continuousOn_const.mul (hs_cont.sub continuousOn_const)).add
      (continuousOn_const.mul hsDot_cont)).add (continuousOn_const.mul hsDDot_cont)))

/-- Finite-horizon parabolic minimum principle and CBF chain on $[0, \tau]$ when
$q_{\mathrm{c}}(t) \ge 0$ on $(0, \tau]$: $T(x, t) \ge T_{\mathrm{m}}$,
$h_2(t) = \varepsilon_1 \ddot{s}(t) + \dot{s}(t) \ge 0$, and $h_1(t) = \dot{s}(t) \ge 0$. -/
theorem ClosedLoopThirdOrderSol.cbf_chain_nonneg_on
    {p : ThirdOrderStefanParams} {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ}
    (hinit : IsAdmissibleStefanInitial p.toSecondOrder cfg.toSecondOrder)
    (hv₀ : IsNonnegInitialVelocity cfg.toSecondOrder)
    (ha₀ : IsValidThirdOrderAccel p cfg)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (sol : ClosedLoopThirdOrderSol p cfg s_r c₁ c₂ c₃)
    (hqc : ∀ t ∈ Ioc 0 τ,
      0 ≤ thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot t) :
    (∀ t ∈ Icc 0 τ, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t) ∧
    (∀ t ∈ Icc 0 τ, 0 ≤ thirdOrderCbfH2 p sol.sDot sol.sDDot t) ∧
    (∀ t ∈ Icc 0 τ, 0 ≤ sol.sDot t) := by
  have hT_ge : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t := by
    have hw := weak_min_principle_moving_domain p.hα p.hk hτ
      (fun r hr ↦ sol.hs_pos r hr.1)
      (fun r hr ↦ (sol.hs_deriv_Ici r hr.1).continuousWithinAt.mono fun _ h ↦ h.1)
      (sol.hT_cont.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩)
      (sol.hTx_cont.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩)
      (fun r hr y hy ↦ sol.hT_dx_Icc r hr.1 y hy)
      (fun r hr y hy ↦ sol.hTx_dx r hr.1 y hy)
      (fun r hr y hy ↦ sol.hT_dt r hr.1 y hy)
      (fun r hr y hy ↦ sol.hpde r hr.1 y hy)
      (fun r hr ↦ sol.hbc_left r hr.1)
      hqc
      (fun r hr ↦ sol.hbc_right r hr.1)
      (fun y hy ↦ by
        rw [sol.hic_s] at hy
        rw [sol.hic_T y hy]
        exact hinit.2.2.2.1 y hy)
    exact hw.1
  have hTx_nonpos : ∀ t ∈ Icc 0 τ, sol.Tx (sol.s t) t ≤ 0 := fun t ht ↦ by
    have hst := sol.hs_pos t ht.1
    exact derivWithin_nonpos_of_min_right hst
      (fun x hx ↦ by rw [sol.hbc_right t ht.1]; exact hT_ge t ht x hx)
      (sol.hT_dx_Icc t ht.1 (sol.s t) ⟨hst.le, le_rfl⟩)
  -- Grönwall lower bound on h₂(t) = ε₁ s''(t) + s'(t) ≥ h₂(0) * exp(-t / ε₂) ≥ 0
  have hh2_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ thirdOrderCbfH2 p sol.sDot sol.sDDot t := by
    intro t ht
    let h₂ := thirdOrderCbfH2 p sol.sDot sol.sDDot
    let g₂ : ℝ → ℝ := fun r ↦ Real.exp (r / p.ε₂) * h₂ r
    have hh₂_deriv : ∀ r > 0, HasDerivAt h₂ (thirdOrderCbfH2Dot p sol.sDDot sol.sDDDot r) r :=
      fun r hr ↦ ((sol.hsDDot_deriv r hr).const_mul p.ε₁).add (sol.hsDot_deriv r hr)
    have hh₂_cont : ContinuousOn h₂ (Icc 0 t) :=
      (continuousOn_const.mul (fun (r : ℝ) (hr : r ∈ Icc 0 t) ↦
        (sol.hsDDot_deriv_Ici r hr.1).continuousWithinAt.mono
          fun (_ : ℝ) (h : _ ∈ Icc 0 t) ↦ h.1)).add
        (fun (r : ℝ) (hr : r ∈ Icc 0 t) ↦
          (sol.hsDot_deriv_Ici r hr.1).continuousWithinAt.mono
            fun (_ : ℝ) (h : _ ∈ Icc 0 t) ↦ h.1)
    have hg₂_cont : ContinuousOn g₂ (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_id.div_const p.ε₂)).continuousOn.mul hh₂_cont
    have hd_exp₂ : ∀ r : ℝ,
        HasDerivAt (fun u : ℝ ↦ Real.exp (u / p.ε₂)) (p.ε₂⁻¹ * Real.exp (r / p.ε₂)) r :=
      fun r ↦ ((hasDerivAt_id r).div_const p.ε₂).exp.congr_deriv
        (by simp [div_eq_mul_inv, mul_comm])
    have hg₂_deriv : ∀ r ∈ Ioo 0 t, 0 ≤ deriv g₂ r := fun r hr ↦ by
      have hd_g : HasDerivAt g₂ (Real.exp (r / p.ε₂) *
          (p.ε₂⁻¹ * (p.ε₂ * thirdOrderCbfH2Dot p sol.sDDot sol.sDDDot r + h₂ r))) r := by
        refine ((hd_exp₂ r).mul (hh₂_deriv r hr.1)).congr_deriv ?_
        have hε₂ : p.ε₂ ≠ 0 := p.hε₂.ne'
        field_simp [hε₂]; ring
      rw [hd_g.deriv]
      have hchain := (thirdOrderCbfChain_iff_ode3 p sol.sDot sol.sDDot sol.sDDDot
        (sol.Tx (sol.s r) r) r).mpr (sol.hode3 r hr.1)
      have hTx := hTx_nonpos r ⟨hr.1.le, hr.2.le.trans ht.2⟩
      have hpos_rhs : 0 ≤ p.ε₂ * thirdOrderCbfH2Dot p sol.sDDot sol.sDDDot r + h₂ r := by
        dsimp [h₂]; nlinarith [hchain.2, p.hβ]
      positivity [p.hε₂]
    have hmono₂ : MonotoneOn g₂ (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg₂_cont
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact ((hd_exp₂ r).mul (hh₂_deriv r hr.1)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact hg₂_deriv r hr)
    have h0t := hmono₂ ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp [g₂, h₂, thirdOrderCbfH2] at h0t
    rw [zero_div, Real.exp_zero, one_mul, sol.hic_sDDot, sol.hic_sDot] at h0t
    have hh₂_0 : 0 ≤ p.ε₁ * cfg.a₀ + cfg.v₀ :=
      (isValidThirdOrderAccel_iff_h2_nonneg p cfg).mp ha₀
    have hmul := mul_nonneg (Real.exp_pos (-t / p.ε₂)).le (hh₂_0.trans h0t)
    have hexp_id : Real.exp (-t / p.ε₂) * (Real.exp (t / p.ε₂) *
        (p.ε₁ * sol.sDDot t + sol.sDot t)) = p.ε₁ * sol.sDDot t + sol.sDot t := by
      rw [← mul_assoc, ← Real.exp_add, show -t / p.ε₂ + t / p.ε₂ = 0 by ring,
        Real.exp_zero, one_mul]
    dsimp [thirdOrderCbfH2]; linarith
  -- Grönwall lower bound on h₁(t) = s'(t) ≥ v₀ * exp(-t / ε₁) ≥ 0
  have hsDot_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ sol.sDot t := by
    intro t ht
    let g₁ : ℝ → ℝ := fun r ↦ Real.exp (r / p.ε₁) * sol.sDot r
    have hg₁_cont : ContinuousOn g₁ (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_id.div_const p.ε₁)).continuousOn.mul
        (fun (r : ℝ) (hr : r ∈ Icc 0 t) ↦
          (sol.hsDot_deriv_Ici r hr.1).continuousWithinAt.mono
            fun (_ : ℝ) (h : _ ∈ Icc 0 t) ↦ h.1)
    have hd_exp₁ : ∀ r : ℝ,
        HasDerivAt (fun u : ℝ ↦ Real.exp (u / p.ε₁)) (p.ε₁⁻¹ * Real.exp (r / p.ε₁)) r :=
      fun r ↦ ((hasDerivAt_id r).div_const p.ε₁).exp.congr_deriv
        (by simp [div_eq_mul_inv, mul_comm])
    have hg₁_deriv : ∀ r ∈ Ioo 0 t, 0 ≤ deriv g₁ r := fun r hr ↦ by
      have hd_g : HasDerivAt g₁
          (Real.exp (r / p.ε₁) * (p.ε₁⁻¹ * thirdOrderCbfH2 p sol.sDot sol.sDDot r)) r := by
        refine ((hd_exp₁ r).mul (sol.hsDot_deriv r hr.1)).congr_deriv ?_
        have hε₁ : p.ε₁ ≠ 0 := p.hε₁.ne'
        dsimp [thirdOrderCbfH2]; field_simp [hε₁]; ring
      rw [hd_g.deriv]
      have hh₂ := hh2_nonneg r ⟨hr.1.le, hr.2.le.trans ht.2⟩
      positivity [p.hε₁]
    have hmono₁ : MonotoneOn g₁ (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg₁_cont
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact ((hd_exp₁ r).mul (sol.hsDot_deriv r hr.1)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact hg₁_deriv r hr)
    have h0t := hmono₁ ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp [g₁] at h0t
    rw [zero_div, Real.exp_zero, one_mul, sol.hic_sDot] at h0t
    have hmul := mul_nonneg (Real.exp_pos (-t / p.ε₁)).le (hv₀.trans h0t)
    have hexp_id : Real.exp (-t / p.ε₁) * (Real.exp (t / p.ε₁) * sol.sDot t) = sol.sDot t := by
      rw [← mul_assoc, ← Real.exp_add, show -t / p.ε₁ + t / p.ε₁ = 0 by ring,
        Real.exp_zero, one_mul]
    linarith
  exact ⟨hT_ge, hh2_nonneg, hsDot_nonneg⟩

/-- **Repaired Proposition 2 (`HighOrder_2.tex`, Section VI)**: Under Assumptions 1, 2, 5, 6, 7,
and the repaired Assumption 8 (`IsSafeGainThirdOrder`), any closed-loop classical solution of the
third-order Stefan problem satisfies strict control positivity $q_{\mathrm{c}}(t) > 0$,
temperature non-freezing $T(x, t) \ge T_{\mathrm{m}}$, CBF positivity
$h_2(t) = \varepsilon_1 \ddot{s}(t) + \dot{s}(t) \ge 0$, velocity nonnegativity $\dot{s}(t) \ge 0$,
and safe setpoint tracking $s_0 \le s(t) \le s_{\mathrm{r}}$ for all $t \ge 0$. -/
theorem ClosedLoopThirdOrderSol.safety_and_positivity
    {p : ThirdOrderStefanParams} {cfg : ThirdOrderInitialConfig} {s_r c₁ c₂ c₃ : ℝ}
    (hinit : IsAdmissibleStefanInitial p.toSecondOrder cfg.toSecondOrder)
    (hv₀ : IsNonnegInitialVelocity cfg.toSecondOrder)
    (ha₀ : IsValidThirdOrderAccel p cfg)
    (hc₁₂ : IsValidThirdOrderGain12 c₁ c₂)
    (hsafe : IsSafeGainThirdOrder p cfg s_r c₁ c₂ c₃)
    (sol : ClosedLoopThirdOrderSol p cfg s_r c₁ c₂ c₃) :
    (∀ t ≥ 0,
      0 < thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot t) ∧
    (∀ t ≥ 0, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t) ∧
    (∀ t ≥ 0, 0 ≤ thirdOrderCbfH2 p sol.sDot sol.sDDot t) ∧
    (∀ t ≥ 0, 0 ≤ sol.sDot t) ∧
    (∀ t ≥ 0, cfg.s₀ ≤ sol.s t ∧ sol.s t ≤ s_r) := by
  let qc := thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ sol.T sol.s sol.sDot sol.sDDot
  have hqc_cont : ContinuousOn qc (Ici 0) := sol.thirdOrderFeedbackHeatFlux_continuousOn
  have hqc0_pos : 0 < qc 0 := sol.thirdOrderFeedbackHeatFlux_zero_pos hinit.1.le hsafe
  have hc₃_pos : 0 < c₃ := lt_of_lt_of_le (lt_of_lt_of_le hc₁₂.1 hc₁₂.2) hsafe.1
  -- Step 1: Prove qc(t) > 0 for all t ≥ 0 by contradiction barrier
  have hqc_pos : ∀ t ≥ 0, 0 < qc t := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t₁, ht₁_nn, hqc_t₁⟩ := hneg
    let S_bad : Set ℝ := {t ∈ Ici 0 | qc t ≤ 0}
    have hS_ne : S_bad.Nonempty := ⟨t₁, ht₁_nn, hqc_t₁⟩
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ ht ↦ ht.1⟩
    set t_star : ℝ := sInf S_bad
    have ht_star_nn : 0 ≤ t_star := le_csInf hS_ne fun _ ht ↦ ht.1
    have hS_closed : IsClosed S_bad :=
      hqc_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have ht_star_mem : t_star ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have hqc_t_star_le : qc t_star ≤ 0 := ht_star_mem.2
    have ht_star_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_star_nn with h0 | hpos
      · rw [← h0] at hqc_t_star_le; linarith
      · exact hpos
    have hqc_nonneg_Ico : ∀ t ∈ Ico 0 t_star, 0 ≤ qc t := fun t ht ↦ by
      by_contra hlt
      push Not at hlt
      have hle : t_star ≤ t := csInf_le hS_bdd ⟨ht.1, hlt.le⟩
      linarith [ht.2]
    have hqc_t_star_ge : 0 ≤ qc t_star := by
      by_contra hlt
      push Not at hlt
      have hcont_at : ContinuousAt qc t_star :=
        (hqc_cont t_star ht_star_nn).continuousAt
          (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, ht_star_pos⟩)
      have hev : ∀ᶠ r in 𝓝[<] t_star, qc r < 0 ∧ r ∈ Ioo 0 t_star :=
        ((hcont_at.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT ht_star_pos)
      obtain ⟨r, hr_neg, hr_mem⟩ := hev.exists
      linarith [hqc_nonneg_Ico r ⟨hr_mem.1.le, hr_mem.2⟩]
    have hqc_nonneg_on : ∀ t ∈ Icc 0 t_star, 0 ≤ qc t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hqc_t_star_ge
      · exact hqc_nonneg_Ico t ⟨ht.1, hlt⟩
    obtain ⟨_, hh2_on, hsDot_on⟩ := sol.cbf_chain_nonneg_on hinit hv₀ ha₀ ht_star_nn
      (fun t ht ↦ hqc_nonneg_on t ⟨ht.1.le, ht.2⟩)
    -- Grönwall integration of qc'(r) ≥ -c₃ qc(r) on [0, t_star] (Eq. (67))
    let g : ℝ → ℝ := fun r ↦ Real.exp (c₃ * r) * qc r
    have hg_cont : ContinuousOn g (Icc 0 t_star) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hqc_cont.mono fun _ hr ↦ hr.1)
    have hd_exp : ∀ r : ℝ,
        HasDerivAt (fun u : ℝ ↦ Real.exp (c₃ * u)) (c₃ * Real.exp (c₃ * r)) r := fun r ↦
      (((hasDerivAt_id r).const_mul c₃).exp).congr_deriv (by simp [mul_comm])
    have hg_deriv : ∀ r ∈ Ioo 0 t_star, 0 ≤ deriv g r := fun r hr ↦ by
      have hd_g : HasDerivAt g (Real.exp (c₃ * r) *
          ((p.k / p.β) * ((c₃ - c₁) * sol.sDot r +
            (p.ε₁ + p.ε₂) * (c₃ - c₂) * sol.sDDot r))) r := by
        refine ((hd_exp r).mul (sol.thirdOrderFeedbackHeatFlux_hasDerivAt hr.1)).congr_deriv ?_
        ring
      rw [hd_g.deriv]
      have hr_mem : r ∈ Icc 0 t_star := ⟨hr.1.le, hr.2.le⟩
      have hh2 := hh2_on r hr_mem
      have hsDot := hsDot_on r hr_mem
      have hε₁ : p.ε₁ ≠ 0 := p.hε₁.ne'
      have hslope_nn : 0 ≤ (c₃ - c₁) * sol.sDot r +
          (p.ε₁ + p.ε₂) * (c₃ - c₂) * sol.sDDot r := by
        have hdecomp : p.ε₁ * ((c₃ - c₁) * sol.sDot r +
            (p.ε₁ + p.ε₂) * (c₃ - c₂) * sol.sDDot r) =
            (p.ε₁ + p.ε₂) * (c₃ - c₂) * thirdOrderCbfH2 p sol.sDot sol.sDDot r +
              (((p.ε₁ + p.ε₂) * c₂ - p.ε₁ * c₁) - p.ε₂ * c₃) * sol.sDot r := by
          dsimp [thirdOrderCbfH2]; ring
        have h1 : 0 ≤ (p.ε₁ + p.ε₂) * (c₃ - c₂) * thirdOrderCbfH2 p sol.sDot sol.sDDot r := by
          have : 0 ≤ c₃ - c₂ := sub_nonneg.mpr hsafe.1
          positivity [p.hε₁, p.hε₂]
        have h2 : 0 ≤ (((p.ε₁ + p.ε₂) * c₂ - p.ε₁ * c₁) - p.ε₂ * c₃) * sol.sDot r :=
          mul_nonneg (sub_nonneg.mpr hsafe.2.1) hsDot
        exact nonneg_of_mul_nonneg_right (by linarith) p.hε₁
      positivity [p.hk, p.hβ]
    have hmono : MonotoneOn g (Icc 0 t_star) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t_star) hg_cont
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hd := (hd_exp r).mul (sol.thirdOrderFeedbackHeatFlux_hasDerivAt hr.1)
          exact hd.differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact hg_deriv r hr)
    have h0t := hmono ⟨le_rfl, ht_star_pos.le⟩ ⟨ht_star_pos.le, le_rfl⟩ ht_star_pos.le
    dsimp [g] at h0t
    rw [mul_zero, Real.exp_zero, one_mul] at h0t
    have hrhs_nonpos : Real.exp (c₃ * t_star) * qc t_star ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hqc_t_star_le
    linarith
  -- Step 2: Deduce global bounds T ≥ T_m, h₂ ≥ 0, s' ≥ 0, and s₀ ≤ s(t) ≤ s_r
  have hT_global : ∀ t ≥ 0, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t := fun t ht x hx ↦
    (sol.cbf_chain_nonneg_on hinit hv₀ ha₀ ht
      (fun r hr ↦ (hqc_pos r hr.1.le).le)).1 t ⟨ht, le_rfl⟩ x hx
  have hh2_global : ∀ t ≥ 0, 0 ≤ thirdOrderCbfH2 p sol.sDot sol.sDDot t := fun t ht ↦
    (sol.cbf_chain_nonneg_on hinit hv₀ ha₀ ht
      (fun r hr ↦ (hqc_pos r hr.1.le).le)).2.1 t ⟨ht, le_rfl⟩
  have hsDot_global : ∀ t ≥ 0, 0 ≤ sol.sDot t := fun t ht ↦
    (sol.cbf_chain_nonneg_on hinit hv₀ ha₀ ht
      (fun r hr ↦ (hqc_pos r hr.1.le).le)).2.2 t ⟨ht, le_rfl⟩
  have hs_bounds : ∀ t ≥ 0, cfg.s₀ ≤ sol.s t ∧ sol.s t ≤ s_r := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have hs_cont : ContinuousOn sol.s (Icc 0 t) := fun r hr ↦
        (sol.hs_deriv_Ici r hr.1).continuousWithinAt.mono fun _ h ↦ h.1
      have hmono : MonotoneOn sol.s (Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hs_cont
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (sol.hs_deriv r hr.1).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            rw [(sol.hs_deriv r hr.1).deriv]
            exact hsDot_global r hr.1.le)
      have h0t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rwa [sol.hic_s] at h0t
    · have hqct := hqc_pos t ht
      dsimp [qc] at hqct
      rw [thirdOrderFeedbackHeatFlux_def] at hqct
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m) :=
        intervalIntegral.integral_nonneg (sol.hs_pos t ht).le fun x hx ↦
          sub_nonneg.mpr (hT_global t ht x hx)
      have hterm1 : 0 ≤ (p.k * c₃ / p.α) * (∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m)) := by
        positivity [p.hk, p.hα]
      have hlin_neg : c₁ * (sol.s t - s_r) + c₂ * (p.ε₁ + p.ε₂) * sol.sDot t +
          c₃ * p.ε₁ * p.ε₂ * sol.sDDot t < 0 := by
        have hmul : 0 < (p.k / p.β) * (-(c₁ * (sol.s t - s_r) +
            c₂ * (p.ε₁ + p.ε₂) * sol.sDot t + c₃ * p.ε₁ * p.ε₂ * sol.sDDot t)) := by
          linarith
        have hneg : 0 < -(c₁ * (sol.s t - s_r) + c₂ * (p.ε₁ + p.ε₂) * sol.sDot t +
            c₃ * p.ε₁ * p.ε₂ * sol.sDDot t) :=
          (mul_pos_iff_of_pos_left (div_pos p.hk p.hβ)).mp hmul
        linarith
      have hdecomp : c₂ * (p.ε₁ + p.ε₂) * sol.sDot t + c₃ * p.ε₁ * p.ε₂ * sol.sDDot t =
          c₃ * p.ε₂ * thirdOrderCbfH2 p sol.sDot sol.sDDot t +
            ((p.ε₁ + p.ε₂) * c₂ - p.ε₂ * c₃) * sol.sDot t := by
        dsimp [thirdOrderCbfH2]; ring
      have hh2_term : 0 ≤ c₃ * p.ε₂ * thirdOrderCbfH2 p sol.sDot sol.sDDot t := by
        have := hh2_global t ht
        positivity [p.hε₂]
      have hsDot_term : 0 ≤ ((p.ε₁ + p.ε₂) * c₂ - p.ε₂ * c₃) * sol.sDot t := by
        have hcoeff : 0 ≤ (p.ε₁ + p.ε₂) * c₂ - p.ε₂ * c₃ := by
          have := hsafe.2.1
          nlinarith [p.hε₁, hc₁₂.1]
        exact mul_nonneg hcoeff (hsDot_global t ht)
      have hc₁_term : c₁ * (sol.s t - s_r) < 0 := by linarith
      have hs_sub : sol.s t - s_r < 0 := neg_of_mul_neg_right hc₁_term hc₁₂.1.le
      linarith
  exact ⟨hqc_pos, hT_global, hh2_global, hsDot_global, hs_bounds⟩

/-! ### 5. $3 \times 3$ Lyapunov Coupling Matrix Factorization (Eqs. (68)–(70)) -/

/-- $2 \times 2$ lower-right block $\Gamma = \begin{bmatrix} \gamma_1^2 & \gamma_1 \gamma_2 \\
\gamma_1 \gamma_2 & \gamma_2^2 \end{bmatrix}$ with $\gamma_1 = c_3 - c_1$ and
$\gamma_2 = (\varepsilon_1 + \varepsilon_2)(c_3 - c_2)$ (`HighOrder_2.tex`, Eqs. (69)–(70)). -/
def thirdOrderGammaMat (p : ThirdOrderStefanParams) (c₁ c₂ c₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let γ₁ := c₃ - c₁
  let γ₂ := (p.ε₁ + p.ε₂) * (c₃ - c₂)
  !![γ₁ ^ 2, γ₁ * γ₂;
     γ₁ * γ₂, γ₂ ^ 2]

/-- $3 \times 3$ coupling matrix $S = \frac{1}{\beta^2}\mathrm{diag}(0, \Gamma)$
(`HighOrder_2.tex`, Eq. (68)). -/
noncomputable def thirdOrderLyapMatS (p : ThirdOrderStefanParams) (c₁ c₂ c₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let γ₁ := c₃ - c₁
  let γ₂ := (p.ε₁ + p.ε₂) * (c₃ - c₂)
  !![0, 0, 0;
     0, γ₁ ^ 2 / p.β ^ 2, γ₁ * γ₂ / p.β ^ 2;
     0, γ₁ * γ₂ / p.β ^ 2, γ₂ ^ 2 / p.β ^ 2]

/-- Exact rank-one matrix factorization $A^\top K K^\top A = \frac{1}{\beta^2}\mathrm{diag}(0,
\Gamma)$ (`HighOrder_2.tex`, Eqs. (68)–(70)). -/
theorem thirdOrderLyapMatS_eq_mul (p : ThirdOrderStefanParams) (c₁ c₂ c₃ : ℝ) :
    (plantMat3 p)ᵀ * Matrix.vecMulVec (gainVec3 p c₁ c₂ c₃) (gainVec3 p c₁ c₂ c₃) *
      plantMat3 p = thirdOrderLyapMatS p c₁ c₂ c₃ := by
  have hε₁ : p.ε₁ ≠ 0 := p.hε₁.ne'
  have hε₂ : p.ε₂ ≠ 0 := p.hε₂.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [thirdOrderLyapMatS, plantMat3, gainVec3,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [hε₁, hε₂, hβ] <;>
    ring

/-- Vanishing of the coupling matrix $S$ at equal gains $c_1 = c_2 = c_3$ (`HighOrder_2.tex`,
p. 4, line 150). -/
theorem thirdOrderLyapMatS_eq_zero_of_eq (p : ThirdOrderStefanParams) (c : ℝ) :
    thirdOrderLyapMatS p c c c = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thirdOrderLyapMatS]

end Papers.arxiv_2510_06571

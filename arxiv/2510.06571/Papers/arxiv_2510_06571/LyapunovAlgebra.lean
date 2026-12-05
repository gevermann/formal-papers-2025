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

public import Papers.arxiv_2510_06571.Control

/-!
# Lyapunov Matrix Equation and Gain Condition Algebra (Section IV)

Formalizes the finite-dimensional matrix and algebraic components of the Lyapunov analysis in
Section IV (`Stability_1.tex`, Eqs. (36), (42), (45)–(51)) of Koga and Krstic (`arXiv:2510.06571`):

- Gain upper bounds $\overline{c}_2$ and $\overline{\overline{c}}_2$ and the stability gain
  condition (`IsStableGainSecondOrder`, Eq. (36)), together with its exact equivalence to both
  the two-case piecewise bound (Eq. (36)) and the quadratic gain inequality (Eq. (51)).
- Explicit positive-definite solution $P$ to the continuous-time Lyapunov equation
  $P(A + BK) + (A + BK)^\top P = -\mathrm{diag}(1, \kappa_2)$ for $Q = \mathrm{diag}(1, \kappa_2)$
  (Eqs. (42), (47)), with explicit quadratic-form coercivity bounds
  $c_{\min} \|X\|^2 \le X^\top P X \le c_{\max} \|X\|^2$.
- Existence of $\kappa_2 > 0$ ensuring strict positive definiteness of $\Lambda$ (Eqs. (45)–(51)).
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open Matrix

/-! ### 1. Stability Gain Condition and Equivalence with Eqs. (36) and (51) -/

/-- Safety gain upper bound $\overline{c}_2(s_0, v_0, T_0, s_{\mathrm{r}})$
(`Stability_1.tex`, p. 3). -/
noncomputable def gainUpperBound1 (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (s_r c₁ : ℝ) : ℝ :=
  c₁ * ((s_r - setpointLowerBoundSecondOrder p cfg) /
    (setpointLowerBoundSecondOrder p cfg - cfg.s₀))

/-- Combined safety-and-stability gain upper bound
$\overline{\overline{c}}_2(s_0, v_0, T_0, s_{\mathrm{r}})$ (`Stability_1.tex`, p. 3). -/
noncomputable def gainUpperBound2 (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (s_r c₁ : ℝ) : ℝ :=
  min (gainUpperBound1 p cfg s_r c₁) ((p.α * p.ε * c₁ + p.α) / (12 * s_r ^ 2 - p.α * p.ε))

/-- Stability gain condition of **Theorem 1 (`thm:stability`)** combining `IsSafeGainSecondOrder`
with $12 s_{\mathrm{r}}^2 (c_2 - c_1) < \alpha (\varepsilon c_2 + 1)$ (Eq. (36), written
division-free so boundary cases are handled uniformly). -/
def IsStableGainSecondOrder (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (s_r c₁ c₂ : ℝ) : Prop :=
  IsSafeGainSecondOrder p cfg s_r c₁ c₂ ∧
    12 * s_r ^ 2 * (c₂ - c₁) < p.α * (p.ε * c₂ + 1)

/-- Exact equivalence between `IsStableGainSecondOrder` and the paper's two-case piecewise gain
condition Eq. (36) whenever $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0) > s_0$. -/
theorem isStableGainSecondOrder_iff_paper_cases {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hstrict : cfg.s₀ < setpointLowerBoundSecondOrder p cfg) :
    IsStableGainSecondOrder p cfg s_r c₁ c₂ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧
        if 12 * s_r ^ 2 ≤ p.α * p.ε then
          c₂ < c₁ + gainUpperBound1 p cfg s_r c₁
        else
          c₂ < c₁ + gainUpperBound2 p cfg s_r c₁ := by
  have hsafe_iff := isSafeGainSecondOrder_iff_ratio (p := p) (cfg := cfg) (s_r := s_r)
    (c₁ := c₁) (c₂ := c₂) hstrict
  have hbar1 : c₁ * (1 + (s_r - setpointLowerBoundSecondOrder p cfg) /
      (setpointLowerBoundSecondOrder p cfg - cfg.s₀)) =
      c₁ + gainUpperBound1 p cfg s_r c₁ := by
    dsimp [gainUpperBound1]; ring
  simp only [IsStableGainSecondOrder, hsafe_iff, hbar1]
  by_cases hcase : 12 * s_r ^ 2 ≤ p.α * p.ε
  · simp only [hcase, ↓reduceIte]
    constructor
    · rintro ⟨⟨hc₁, hc₁₂, hlt1⟩, _⟩
      exact ⟨hc₁, hc₁₂, hlt1⟩
    · rintro ⟨hc₁, hc₁₂, hlt1⟩
      refine ⟨⟨hc₁, hc₁₂, hlt1⟩, ?_⟩
      have h1 : 12 * s_r ^ 2 * (c₂ - c₁) ≤ p.α * p.ε * (c₂ - c₁) :=
        mul_le_mul_of_nonneg_right hcase (sub_nonneg.mpr hc₁₂)
      nlinarith [p.hα, p.hε]
  · simp only [hcase, ↓reduceIte, gainUpperBound2, add_min, lt_min_iff]
    push Not at hcase
    have hden2 : 0 < 12 * s_r ^ 2 - p.α * p.ε := sub_pos.mpr hcase
    have hstab_iff : 12 * s_r ^ 2 * (c₂ - c₁) < p.α * (p.ε * c₂ + 1) ↔
        c₂ < c₁ + (p.α * p.ε * c₁ + p.α) / (12 * s_r ^ 2 - p.α * p.ε) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hden2]
      constructor <;> intro h <;> linarith
    rw [hstab_iff]
    tauto

/-- Equivalence between `12 * s_r ^ 2 * (c₂ - c₁) < p.α * (p.ε * c₂ + 1)` and the quadratic
gain inequality Eq. (51) of `Stability_1.tex`. -/
theorem stableGain_iff_quadratic_bound {p : StefanSecondOrderParams} {s_r c₁ c₂ : ℝ}
    (hsr : 0 < s_r) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    12 * s_r ^ 2 * (c₂ - c₁) < p.α * (p.ε * c₂ + 1) ↔
      144 * s_r ^ 4 * (c₁ - c₂) ^ 2 / (p.α ^ 2 * p.ε ^ 2) < (p.ε⁻¹ + c₂) ^ 2 := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hden_pos : 0 < p.α ^ 2 * p.ε ^ 2 := by positivity [p.hα, p.hε]
  have hL_nonneg : 0 ≤ 12 * s_r ^ 2 * (c₂ - c₁) := by positivity [sub_nonneg.mpr hc₁₂]
  have hR_pos : 0 < p.α * (p.ε * c₂ + 1) := by positivity [p.hα, p.hε]
  have hsq_eq1 : (12 * s_r ^ 2 * (c₂ - c₁)) ^ 2 = 144 * s_r ^ 4 * (c₁ - c₂) ^ 2 := by ring
  have hsq_eq2 : (p.α * (p.ε * c₂ + 1)) ^ 2 = (p.ε⁻¹ + c₂) ^ 2 * (p.α ^ 2 * p.ε ^ 2) := by
    field_simp [hε]; ring
  rw [div_lt_iff₀ hden_pos, ← hsq_eq1, ← hsq_eq2]
  constructor
  · intro hlt
    exact sq_lt_sq.mpr (by rw [abs_of_nonneg hL_nonneg, abs_of_pos hR_pos]; exact hlt)
  · intro hsq
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg hL_nonneg, abs_of_pos hR_pos] at habs

/-! ### 2. Explicit Solution $P$ of the Lyapunov Equation (Eqs. (42), (47)) -/

/-- Auxiliary parameter $d_1 := \varepsilon^{-1} c_1$ (`Stability_1.tex`, p. 3). -/
noncomputable def lyapParamD1 (p : StefanSecondOrderParams) (c₁ : ℝ) : ℝ :=
  p.ε⁻¹ * c₁

theorem lyapParamD1_def (p : StefanSecondOrderParams) (c₁ : ℝ) :
    lyapParamD1 p c₁ = p.ε⁻¹ * c₁ :=
  rfl

/-- Auxiliary parameter $d_2 := \varepsilon^{-1} + c_2$ (`Stability_1.tex`, p. 3). -/
noncomputable def lyapParamD2 (p : StefanSecondOrderParams) (c₂ : ℝ) : ℝ :=
  p.ε⁻¹ + c₂

theorem lyapParamD2_def (p : StefanSecondOrderParams) (c₂ : ℝ) :
    lyapParamD2 p c₂ = p.ε⁻¹ + c₂ :=
  rfl

/-- Explicit positive-definite solution $P \in \mathbb{R}^{2 \times 2}$ to
$P(A + BK) + (A + BK)^\top P = -\mathrm{diag}(1, \kappa_2)$ (Eq. (47) with $\lambda_1 = 1$,
$\lambda_2 = \kappa_2$). -/
noncomputable def lyapMatP (p : StefanSecondOrderParams) (c₁ c₂ κ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let d₁ := lyapParamD1 p c₁
  let d₂ := lyapParamD2 p c₂
  !![(1 / d₂ + d₁ * κ₂ / d₂ + d₂ / d₁) / 2, (1 / d₁) / 2;
     (1 / d₁) / 2, (1 / (d₁ * d₂) + κ₂ / d₂) / 2]

theorem lyapMatP_def (p : StefanSecondOrderParams) (c₁ c₂ κ₂ : ℝ) :
    lyapMatP p c₁ c₂ κ₂ =
      let d₁ := lyapParamD1 p c₁
      let d₂ := lyapParamD2 p c₂
      !![(1 / d₂ + d₁ * κ₂ / d₂ + d₂ / d₁) / 2, (1 / d₁) / 2;
         (1 / d₁) / 2, (1 / (d₁ * d₂) + κ₂ / d₂) / 2] :=
  rfl

/-- Symmetry $P^\top = P$. -/
theorem lyapMatP_transpose (p : StefanSecondOrderParams) (c₁ c₂ κ₂ : ℝ) :
    (lyapMatP p c₁ c₂ κ₂)ᵀ = lyapMatP p c₁ c₂ κ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapMatP]

/-- Closed-loop state matrix $A_{\mathrm{cl}} := A + B K$ (Eq. (21)). -/
noncomputable def closedLoopMat2 (p : StefanSecondOrderParams) (c₁ c₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  plantMat2 p + Matrix.vecMulVec (inputVec2 p) (gainVec2 p c₁ c₂)

theorem closedLoopMat2_def (p : StefanSecondOrderParams) (c₁ c₂ : ℝ) :
    closedLoopMat2 p c₁ c₂ = plantMat2 p + Matrix.vecMulVec (inputVec2 p) (gainVec2 p c₁ c₂) :=
  rfl

/-- Explicit verification of the continuous-time Lyapunov equation (Eqs. (42), (47)):
$P(A + BK) + (A + BK)^\top P = -\mathrm{diag}(1, \kappa_2)$. -/
theorem lyapMatP_lyapunov_eq (p : StefanSecondOrderParams) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) (κ₂ : ℝ) :
    lyapMatP p c₁ c₂ κ₂ * closedLoopMat2 p c₁ c₂ +
      (closedLoopMat2 p c₁ c₂)ᵀ * lyapMatP p c₁ c₂ κ₂ =
      -!![1, 0; 0, κ₂] := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hd₁_ne : lyapParamD1 p c₁ ≠ 0 := by
    dsimp [lyapParamD1]; positivity [p.hε]
  have hd₂_ne : lyapParamD2 p c₂ ≠ 0 := by
    dsimp [lyapParamD2]; positivity [p.hε]
  have hd₂_expr : 1 + p.ε * c₂ ≠ 0 := by positivity [p.hε]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lyapMatP, closedLoopMat2, plantMat2_def, inputVec2_def, gainVec2_def,
      lyapParamD1, lyapParamD2,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hε, hβ, hd₁_ne, hd₂_ne, hd₂_expr] <;>
    ring

/-- Explicit quadratic-form positivity and upper/lower bounds for $P$: there exist
$0 < c_{\min} \le c_{\max}$ such that
$c_{\min} (X_0^2 + X_1^2) \le X^\top P X \le c_{\max} (X_0^2 + X_1^2)$ for all
$X \in \mathbb{R}^2$. -/
theorem lyapMatP_quadratic_bounds (p : StefanSecondOrderParams) {c₁ c₂ κ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hκ₂ : 0 < κ₂) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ c_min ≤ c_max ∧
      ∀ X : Fin 2 → ℝ,
        c_min * (X 0 ^ 2 + X 1 ^ 2) ≤ X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X) ∧
        X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X) ≤ c_max * (X 0 ^ 2 + X 1 ^ 2) := by
  set d₁ : ℝ := lyapParamD1 p c₁
  set d₂ : ℝ := lyapParamD2 p c₂
  have hd₁ : 0 < d₁ := by dsimp [d₁, lyapParamD1]; positivity [p.hε]
  have hd₂ : 0 < d₂ := by dsimp [d₂, lyapParamD2]; positivity [p.hε]
  set P₁₁ : ℝ := (1 / d₂ + d₁ * κ₂ / d₂ + d₂ / d₁) / 2
  set P₁₂ : ℝ := (1 / d₁) / 2
  set P₂₂ : ℝ := (1 / (d₁ * d₂) + κ₂ / d₂) / 2
  have hP₁₁_pos : 0 < P₁₁ := by dsimp [P₁₁]; positivity
  have hP₂₂_pos : 0 < P₂₂ := by dsimp [P₂₂]; positivity
  set D : ℝ := P₁₁ * P₂₂ - P₁₂ ^ 2
  have hdet_pos : 0 < D := by
    have hdet_eq : D =
        (1 / (d₁ * d₂ ^ 2) + 2 * κ₂ / d₂ ^ 2 + d₁ * κ₂ ^ 2 / d₂ ^ 2 + κ₂ / d₁) / 4 := by
      dsimp [D, P₁₁, P₁₂, P₂₂]
      field_simp [hd₁.ne', hd₂.ne']; ring
    rw [hdet_eq]; positivity
  set r : ℝ := |P₁₂| / P₁₁
  set θ : ℝ := min 1 (D / (2 * P₁₁ ^ 2 * (1 + r ^ 2)))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  set c_min : ℝ := min (θ * (P₁₁ / (2 * (1 + r ^ 2)))) (D / (2 * P₁₁))
  set c_max : ℝ := P₁₁ + P₂₂ + |P₁₂|
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hquad_eq : ∀ X : Fin 2 → ℝ,
      X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X) = P₁₁ * X 0 ^ 2 + 2 * P₁₂ * X 0 * X 1 + P₂₂ * X 1 ^ 2 := by
    intro X
    simp only [lyapMatP, P₁₁, P₁₂, P₂₂, d₁, d₂, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hlow_all : ∀ X : Fin 2 → ℝ,
      c_min * (X 0 ^ 2 + X 1 ^ 2) ≤ X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X) := by
    intro X
    rw [hquad_eq]
    have hsplit : P₁₁ * X 0 ^ 2 + 2 * P₁₂ * X 0 * X 1 + P₂₂ * X 1 ^ 2 =
        P₁₁ * (X 0 + (P₁₂ / P₁₁) * X 1) ^ 2 + (D / P₁₁) * X 1 ^ 2 := by
      dsimp [D]; field_simp [hP₁₁_pos.ne']; ring
    rw [hsplit]
    have hX0_sq : X 0 ^ 2 ≤ 2 * (X 0 + (P₁₂ / P₁₁) * X 1) ^ 2 + 2 * r ^ 2 * X 1 ^ 2 := by
      have h2 : ((P₁₂ / P₁₁) * X 1) ^ 2 = r ^ 2 * X 1 ^ 2 := by
        dsimp [r]; rw [div_pow, sq_abs]; ring
      nlinarith [sq_nonneg ((X 0 + (P₁₂ / P₁₁) * X 1) + (P₁₂ / P₁₁) * X 1)]
    have hθ_le_one : θ ≤ 1 := min_le_left _ _
    have hθ_le_D : θ ≤ D / (2 * P₁₁ ^ 2 * (1 + r ^ 2)) := min_le_right _ _
    have hr1 : 0 < 1 + r ^ 2 := by positivity
    have h1 : (θ * (P₁₁ / (2 * (1 + r ^ 2)))) * X 0 ^ 2 ≤
        P₁₁ * (X 0 + (P₁₂ / P₁₁) * X 1) ^ 2 + (D / (2 * P₁₁)) * X 1 ^ 2 := by
      have hcoeff_r : (θ * (P₁₁ / (2 * (1 + r ^ 2)))) * (2 * r ^ 2) ≤ D / (2 * P₁₁) := by
        have hmul_r : θ * (2 * P₁₁ ^ 2 * (1 + r ^ 2)) ≤ D :=
          (le_div_iff₀ (by positivity)).mp hθ_le_D
        have hθP : θ * P₁₁ ≤ D / (2 * P₁₁) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg r]
        have hr_frac : r ^ 2 / (1 + r ^ 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) hr1.le
        calc (θ * (P₁₁ / (2 * (1 + r ^ 2)))) * (2 * r ^ 2)
            = (θ * P₁₁) * (r ^ 2 / (1 + r ^ 2)) := by field_simp [hr1.ne']
          _ ≤ (D / (2 * P₁₁)) * 1 :=
              mul_le_mul hθP hr_frac (by positivity) (by positivity)
          _ = D / (2 * P₁₁) := mul_one _
      calc (θ * (P₁₁ / (2 * (1 + r ^ 2)))) * X 0 ^ 2
          ≤ (θ * (P₁₁ / (2 * (1 + r ^ 2)))) *
              (2 * (X 0 + (P₁₂ / P₁₁) * X 1) ^ 2 + 2 * r ^ 2 * X 1 ^ 2) :=
            mul_le_mul_of_nonneg_left hX0_sq (by positivity)
        _ = (θ * (P₁₁ / (1 + r ^ 2))) * (X 0 + (P₁₂ / P₁₁) * X 1) ^ 2 +
              ((θ * (P₁₁ / (2 * (1 + r ^ 2)))) * (2 * r ^ 2)) * X 1 ^ 2 := by
            field_simp [hr1.ne']
        _ ≤ P₁₁ * (X 0 + (P₁₂ / P₁₁) * X 1) ^ 2 + (D / (2 * P₁₁)) * X 1 ^ 2 := by
            have hdiv_le : θ * (P₁₁ / (1 + r ^ 2)) ≤ P₁₁ := by
              have hle1 : P₁₁ / (1 + r ^ 2) ≤ P₁₁ :=
                div_le_self hP₁₁_pos.le (by linarith [sq_nonneg r])
              nlinarith
            nlinarith [sq_nonneg (X 0 + (P₁₂ / P₁₁) * X 1), sq_nonneg (X 1)]
    have hcmin1 : c_min ≤ θ * (P₁₁ / (2 * (1 + r ^ 2))) := min_le_left _ _
    have hcmin2 : c_min ≤ D / (2 * P₁₁) := min_le_right _ _
    have hlow0 : c_min * X 0 ^ 2 ≤ (θ * (P₁₁ / (2 * (1 + r ^ 2)))) * X 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcmin1 (sq_nonneg _)
    have hlow1 : c_min * X 1 ^ 2 ≤ (D / (2 * P₁₁)) * X 1 ^ 2 :=
      mul_le_mul_of_nonneg_right hcmin2 (sq_nonneg _)
    have hD_two : (D / (2 * P₁₁)) * X 1 ^ 2 + (D / (2 * P₁₁)) * X 1 ^ 2 =
        (D / P₁₁) * X 1 ^ 2 := by ring
    rw [mul_add]
    linarith
  have hup_all : ∀ X : Fin 2 → ℝ,
      X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X) ≤ c_max * (X 0 ^ 2 + X 1 ^ 2) := by
    intro X
    rw [hquad_eq]
    have hcross : 2 * P₁₂ * X 0 * X 1 ≤ |P₁₂| * (X 0 ^ 2 + X 1 ^ 2) := by
      have habs : 2 * (P₁₂ * X 0 * X 1) ≤ 2 * |P₁₂ * X 0 * X 1| := by
        linarith [le_abs_self (P₁₂ * X 0 * X 1)]
      have hprod : |P₁₂ * X 0 * X 1| = |P₁₂| * (|X 0| * |X 1|) := by
        rw [abs_mul, abs_mul, mul_assoc]
      have hamgm : 2 * (|X 0| * |X 1|) ≤ X 0 ^ 2 + X 1 ^ 2 := by
        nlinarith [sq_abs (X 0), sq_abs (X 1), sq_nonneg (|X 0| - |X 1|)]
      nlinarith [abs_nonneg P₁₂]
    dsimp [c_max]
    nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  refine ⟨c_min, c_max, hc_min_pos, ?_, fun X ↦ ⟨hlow_all X, hup_all X⟩⟩
  have h0 : 0 < (1 : ℝ) ^ 2 + 0 ^ 2 := by norm_num
  have hle := (hlow_all ![1, 0]).trans (hup_all ![1, 0])
  exact le_of_mul_le_mul_right hle h0

/-! ### 3. Positive Definiteness of $\Lambda$ (Eqs. (45)–(51)) -/

/-- Coupling matrix $S = \frac{(c_1 - c_2)^2}{\beta^2}\begin{bmatrix} 0 & 0 \\ 0 & 1
\end{bmatrix}$ (Eq. (45)). -/
noncomputable def lyapMatS (p : StefanSecondOrderParams) (c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, (c₁ - c₂) ^ 2 / p.β ^ 2]

theorem lyapMatS_def (p : StefanSecondOrderParams) (c₁ c₂ : ℝ) :
    lyapMatS p c₁ c₂ = !![0, 0; 0, (c₁ - c₂) ^ 2 / p.β ^ 2] :=
  rfl

/-- Scalar weight $|Q^{-1/2} P B|^2$ appearing in Eq. (46) (`Stability_1.tex`, p. 3). -/
noncomputable def lyapWeightPB (p : StefanSecondOrderParams) (c₁ c₂ κ₂ : ℝ) : ℝ :=
  let d₁ := lyapParamD1 p c₁
  let d₂ := lyapParamD2 p c₂
  (p.ε⁻¹ ^ 2 * p.β ^ 2 / 4) * (1 / d₁ ^ 2 + (1 / d₁ / d₂ + κ₂ / d₂) ^ 2 / κ₂)

theorem lyapWeightPB_def (p : StefanSecondOrderParams) (c₁ c₂ κ₂ : ℝ) :
    lyapWeightPB p c₁ c₂ κ₂ =
      let d₁ := lyapParamD1 p c₁
      let d₂ := lyapParamD2 p c₂
      (p.ε⁻¹ ^ 2 * p.β ^ 2 / 4) * (1 / d₁ ^ 2 + (1 / d₁ / d₂ + κ₂ / d₂) ^ 2 / κ₂) :=
  rfl

/-- Matrix $\Lambda(\kappa_2) =
\frac{\alpha}{64 s_{\mathrm{r}} |Q^{-1/2} P B|^2}\mathrm{diag}(1, \kappa_2) -
\frac{9 s_{\mathrm{r}}^3}{\alpha} S$ (Eq. (46)). -/
noncomputable def lyapMatLambda (p : StefanSecondOrderParams) (s_r c₁ c₂ κ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let w := p.α / (64 * s_r * lyapWeightPB p c₁ c₂ κ₂)
  !![w, 0; 0, w * κ₂] - ((9 * s_r ^ 3 / p.α) • lyapMatS p c₁ c₂)

theorem lyapMatLambda_def (p : StefanSecondOrderParams) (s_r c₁ c₂ κ₂ : ℝ) :
    lyapMatLambda p s_r c₁ c₂ κ₂ =
      let w := p.α / (64 * s_r * lyapWeightPB p c₁ c₂ κ₂)
      !![w, 0; 0, w * κ₂] - ((9 * s_r ^ 3 / p.α) • lyapMatS p c₁ c₂) :=
  rfl

/-- Existence of $\kappa_2 > 0$ making $\Lambda(\kappa_2)$ strictly positive definite under
`IsStableGainSecondOrder` (Eqs. (49)–(51)). -/
theorem exists_kappa2_lyapMatLambda_posDef {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ} (hsr : 0 < s_r)
    (hstab : IsStableGainSecondOrder p cfg s_r c₁ c₂) :
    ∃ κ₂ μ : ℝ, 0 < κ₂ ∧ 0 < μ ∧
      ∀ X : Fin 2 → ℝ, μ * (X 0 ^ 2 + X 1 ^ 2) ≤ X ⬝ᵥ (lyapMatLambda p s_r c₁ c₂ κ₂ *ᵥ X) := by
  have hc₁ : 0 < c₁ := hstab.1.1
  have hc₁₂ : c₁ ≤ c₂ := hstab.1.2.1
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set d₁ : ℝ := lyapParamD1 p c₁
  set d₂ : ℝ := lyapParamD2 p c₂
  have hd₁ : 0 < d₁ := by dsimp [d₁, lyapParamD1]; positivity [p.hε]
  have hd₂ : 0 < d₂ := by dsimp [d₂, lyapParamD2]; positivity [p.hε]
  have hquad := (stableGain_iff_quadratic_bound hsr hc₁ hc₁₂).mp hstab.2
  set R : ℝ := 144 * s_r ^ 4 * (c₁ - c₂) ^ 2 / (p.α ^ 2 * p.ε ^ 2)
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity [p.hα, p.hε]
  have hd₂_sq_gt : R < d₂ ^ 2 := by dsimp [R, d₂, lyapParamD2]; exact hquad
  set δ : ℝ := d₂ ^ 2 - R
  have hδ_pos : 0 < δ := sub_pos.mpr hd₂_sq_gt
  set A_coeff : ℝ := d₂ ^ 2 + 2 * d₁ + 1
  have hA_pos : 0 < A_coeff := by dsimp [A_coeff]; positivity
  set κ₂ : ℝ := max 1 (2 * (R + 1) * A_coeff / (d₁ ^ 2 * δ))
  have hκ₂_ge_one : 1 ≤ κ₂ := le_max_left _ _
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hwPB_pos : 0 < lyapWeightPB p c₁ c₂ κ₂ := by
    dsimp [lyapWeightPB]; positivity [p.hε, p.hβ]
  set w : ℝ := p.α / (64 * s_r * lyapWeightPB p c₁ c₂ κ₂)
  have hw_pos : 0 < w := by dsimp [w]; positivity [p.hα]
  have hΛ₂₂_pos : 0 < w * κ₂ - (9 * s_r ^ 3 / p.α) * ((c₁ - c₂) ^ 2 / p.β ^ 2) := by
    have hε : p.ε ≠ 0 := p.hε.ne'
    have hβ : p.β ≠ 0 := p.hβ.ne'
    have hα : p.α ≠ 0 := p.hα.ne'
    have hsr_ne : s_r ≠ 0 := hsr.ne'
    set denom : ℝ := (d₂ ^ 2 + 2 * d₁) * κ₂⁻¹ + κ₂⁻¹ ^ 2 + d₁ ^ 2
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    have hwκ₂_eq : w * κ₂ =
        (p.α * p.ε ^ 2 / (16 * s_r * p.β ^ 2)) * (d₁ ^ 2 * d₂ ^ 2 / denom) := by
      dsimp [w, lyapWeightPB, denom]
      change (p.α / (64 * s_r * ((p.ε⁻¹ ^ 2 * p.β ^ 2 / 4) *
        (1 / d₁ ^ 2 + (1 / d₁ / d₂ + κ₂ / d₂) ^ 2 / κ₂)))) * κ₂ =
        (p.α * p.ε ^ 2 / (16 * s_r * p.β ^ 2)) *
          (d₁ ^ 2 * d₂ ^ 2 / ((d₂ ^ 2 + 2 * d₁) * κ₂⁻¹ + κ₂⁻¹ ^ 2 + d₁ ^ 2))
      field_simp [hα, hε, hβ, hsr_ne, hd₁.ne', hd₂.ne', hκ₂_pos.ne']
      ring
    have hdenom_le : denom ≤ d₁ ^ 2 + A_coeff * κ₂⁻¹ := by
      have hinv_le : κ₂⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ₂_ge_one
      dsimp [denom, A_coeff]
      nlinarith [sq_nonneg κ₂⁻¹, inv_nonneg.mpr hκ₂_pos.le]
    have hbound_R : R * denom < d₁ ^ 2 * d₂ ^ 2 := by
      have hκ₂_ge2 : 2 * (R + 1) * A_coeff / (d₁ ^ 2 * δ) ≤ κ₂ := le_max_right _ _
      have hA_inv : (R + 1) * A_coeff * κ₂⁻¹ ≤ d₁ ^ 2 * δ / 2 := by
        have h1 : (R + 1) * A_coeff ≤ κ₂ * (d₁ ^ 2 * δ / 2) := by
          have h2 := (div_le_iff₀ (by positivity)).mp hκ₂_ge2
          linarith
        rw [← div_eq_mul_inv, div_le_iff₀ hκ₂_pos]
        linarith
      have hR_le : R * denom ≤ R * d₁ ^ 2 + (R + 1) * A_coeff * κ₂⁻¹ := by
        nlinarith [inv_nonneg.mpr hκ₂_pos.le]
      dsimp [δ] at hA_inv
      nlinarith [sq_pos_of_pos hd₁]
    rw [hwκ₂_eq]
    have hfrac : R < d₁ ^ 2 * d₂ ^ 2 / denom := (lt_div_iff₀ hdenom_pos).mpr hbound_R
    have hscale : (p.α * p.ε ^ 2 / (16 * s_r * p.β ^ 2)) * R =
        (9 * s_r ^ 3 / p.α) * ((c₁ - c₂) ^ 2 / p.β ^ 2) := by
      dsimp [R]; field_simp [hα, hε, hβ, hsr_ne]; ring
    have hscale_pos : 0 < p.α * p.ε ^ 2 / (16 * s_r * p.β ^ 2) := by
      positivity [p.hα, p.hε, p.hβ]
    rw [← hscale]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left hfrac hscale_pos)
  set Λ₂₂ : ℝ := w * κ₂ - (9 * s_r ^ 3 / p.α) * ((c₁ - c₂) ^ 2 / p.β ^ 2)
  refine ⟨κ₂, min w Λ₂₂, hκ₂_pos, lt_min hw_pos hΛ₂₂_pos, fun X ↦ ?_⟩
  have hquad : X ⬝ᵥ (lyapMatLambda p s_r c₁ c₂ κ₂ *ᵥ X) = w * X 0 ^ 2 + Λ₂₂ * X 1 ^ 2 := by
    simp only [lyapMatLambda, lyapMatS, Λ₂₂, w, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    ring
  rw [hquad]
  have h1 : min w Λ₂₂ ≤ w := min_le_left _ _
  have h2 : min w Λ₂₂ ≤ Λ₂₂ := min_le_right _ _
  nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]

end Papers.arxiv_2510_06571

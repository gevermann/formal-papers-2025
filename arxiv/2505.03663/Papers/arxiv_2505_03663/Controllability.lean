module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.Observability
public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Null Approximate Impulse Controllability and Cost Estimate

This module formalizes **Section 4** (`Lemma 4.1`, `Remark 1`, and `Theorem 4.1`, equations
`\eqref{eqq13}`–`\eqref{eqq9}`, lines 646–750) of El Baggari & Ouelddris (`arXiv:2505.03663`):

1. **Young-type quadratic observability (`Lemma 4.1`, `\label{lem6}`, `\eqref{eqq13}`)**:
   `young_observability_sq` converts the multiplicative single-time observability inequality
   `single_time_observability_semigroup` into the additive quadratic estimate
   $$\|S(T') v_0\|_{L^2(0, 1)}^2 \le \left(\frac{e^{\mathcal{C}(1 + 1/T')}}{\epsilon^\beta}
   \right)^2 \|S(T') v_0\|_{L^2(\omega)}^2 + \epsilon^2 \|v_0\|_{L^2(0, 1)}^2$$
   for all $\epsilon > 0$ and $T' > 0$, with $\beta = (1 - \rho) / \rho > 0$.
2. **Hilbert Uniqueness Method (HUM) variational minimization (`\eqref{eqq19}`, `\eqref{eqq1}`)**:
   `humBilinearForm`, `humFunctional`, `humBilinearForm_isCoercive`, `humMinimizer` via
   `IsCoercive.solutionOfInner`, `humMinimizer_euler_lagrange`, `humFunctional_minimized`, and
   `humFunctional_coercive` (using `Lemma 4.1` on horizon $T - \tau > 0$ together with global
   $L^2(0, 1)$ dissipation `norm_semigroup_antitone` on $[T - \tau, T]$).
3. **Adjoint duality and impulse control synthesis (`\eqref{eqq2}`–`\eqref{eqq9}`)**:
   `humImpulseControl` $f(\cdot, \tau) = K^2 \tilde{v}(\cdot, T - \tau)$,
   `impulsiveMildState_humImpulseControl` proving $y(T) = -\epsilon^2 \tilde{v}_0$, and
   `hum_energy_bound` proving $\frac{1}{K^2}\|f\|_{L^2(\omega)}^2 + \frac{1}{\epsilon^2}\|y(T)\|^2
   \le \|y_0\|^2$.
4. **Main controllability & cost theorem (`Theorem 4.1`, `\label{thm1}`) and `Remark 1`**:
   `null_approx_impulse_controllable_and_cost_le` establishes null approximate impulse
   controllability for every $0 < \tau < T$ and the cost bound
   $\mathcal{P}(T, \epsilon) \le \epsilon^{-\beta} e^{\mathcal{C}(1 + \frac{1}{T - \tau})}$;
   `approx_impulse_controllable_of_denseRange` establishes equivalence with general approximate
   impulse controllability when $\mathcal{R}(e^{T\mathcal{A}})$ is dense in $L^2(0, 1)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2505_03663

/-! ### Quadratic Young Observability (`Lemma 4.1`, `\label{lem6}`, `\eqref{eqq13}`) -/

/-- Quadratic Young-type observability inequality: for $\alpha \in (0, 1)$, $\kappa \in (0, 1)$,
and $\beta_0 \beta_1 \ge 0$ with $\beta_1 \ne 0$, there exist $\mathcal{C} > 0$ and $\beta > 0$
such that for every $\epsilon > 0$, every horizon $T' > 0$, and every $v_0 \in L^2(0, 1)$, the
canonical degenerate Robin contraction semigroup $S = (e^{t\mathcal{A}})_{t \ge 0}$ satisfies
$$\|S(T') v_0\|_{L^2(0, 1)}^2 \le \left(\frac{e^{\mathcal{C}(1 + 1/T')}}{\epsilon^\beta}\right)^2
\|S(T') v_0\|_{L^2(\omega)}^2 + \epsilon^2 \|v_0\|_{L^2(0, 1)}^2.$$ -/
theorem young_observability_sq {α κ β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁) :
    ∃ C > (0 : ℝ), ∃ β > (0 : ℝ),
      ∀ (ε : ℝ), 0 < ε → ∀ (T' : ℝ), 0 < T' → ∀ v₀ : L2Unit,
        ‖(degenerateRobinSemigroup hα hH.2.1 hH.2.2).realOperator T' v₀‖ ^ 2 ≤
          ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 *
            ‖restrictControl κ hH.1
              ((degenerateRobinSemigroup hα hH.2.1 hH.2.2).realOperator T' v₀)‖ ^ 2 +
            ε ^ 2 * ‖v₀‖ ^ 2 := by
  obtain ⟨C, hC, ρ, hρ, hobs⟩ := single_time_observability_semigroup hα hH
  set S := degenerateRobinSemigroup hα hH.2.1 hH.2.2
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  set β : ℝ := (1 - ρ) / ρ
  have hβ_pos : 0 < β := div_pos h1ρ_pos hρ.1
  refine ⟨C, hC, β, hβ_pos, fun ε hε T' hT' v₀ ↦ ?_⟩
  have h1 := hobs T' hT' v₀
  set A : ℝ := Real.exp (C * (1 + 1 / T')) * ‖restrictControl κ hH.1 (S.realOperator T' v₀)‖
  set B : ℝ := ‖v₀‖
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := norm_nonneg _
  have hsq1 : ‖S.realOperator T' v₀‖ ^ 2 ≤ (A ^ 2) ^ ρ * (B ^ 2) ^ (1 - ρ) := by
    have hsq : ‖S.realOperator T' v₀‖ ^ 2 ≤ (A ^ ρ * B ^ (1 - ρ)) ^ 2 := by gcongr
    calc ‖S.realOperator T' v₀‖ ^ 2
        ≤ (A ^ ρ * B ^ (1 - ρ)) ^ 2 := hsq
      _ = (A ^ ρ) ^ 2 * (B ^ (1 - ρ)) ^ 2 := mul_pow _ _ _
      _ = A ^ (ρ * 2) * B ^ ((1 - ρ) * 2) := by
          rw [← Real.rpow_mul_natCast hA_nn, ← Real.rpow_mul_natCast hB_nn]
          norm_num
      _ = (A ^ 2) ^ ρ * (B ^ 2) ^ (1 - ρ) := by
          rw [← Real.rpow_natCast_mul hA_nn, ← Real.rpow_natCast_mul hB_nn]
          norm_num
          ring_nf
  set c : ℝ := (1 - ρ) / ε ^ 2
  have hc_pos : 0 < c := by positivity
  set p₁ : ℝ := c ^ β * A ^ 2
  set p₂ : ℝ := c⁻¹ * B ^ 2
  have hp₁_nn : 0 ≤ p₁ := by positivity
  have hp₂_nn : 0 ≤ p₂ := by positivity
  have hgeom : (A ^ 2) ^ ρ * (B ^ 2) ^ (1 - ρ) = p₁ ^ ρ * p₂ ^ (1 - ρ) := by
    have hc_prod : (c ^ β) ^ ρ * (c⁻¹) ^ (1 - ρ) = 1 := by
      rw [← Real.rpow_mul hc_pos.le,
        show β * ρ = 1 - ρ by dsimp only [β]; field_simp [hρ.1.ne'],
        ← Real.mul_rpow hc_pos.le (inv_nonneg.mpr hc_pos.le),
        mul_inv_cancel₀ hc_pos.ne', Real.one_rpow]
    calc (A ^ 2) ^ ρ * (B ^ 2) ^ (1 - ρ)
        = ((c ^ β) ^ ρ * (c⁻¹) ^ (1 - ρ)) * ((A ^ 2) ^ ρ * (B ^ 2) ^ (1 - ρ)) := by
          rw [hc_prod, one_mul]
      _ = ((c ^ β) ^ ρ * (A ^ 2) ^ ρ) * ((c⁻¹) ^ (1 - ρ) * (B ^ 2) ^ (1 - ρ)) := by ring
      _ = p₁ ^ ρ * p₂ ^ (1 - ρ) := by
          rw [← Real.mul_rpow (by positivity) (sq_nonneg _),
            ← Real.mul_rpow (by positivity) (sq_nonneg _)]
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hρ.1.le h1ρ_pos.le hp₁_nn hp₂_nn
    (add_sub_cancel ρ 1)
  have hterm1_le : ρ * p₁ ≤ ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 *
      ‖restrictControl κ hH.1 (S.realOperator T' v₀)‖ ^ 2 := by
    have hc_rpow : c ^ β = (1 - ρ) ^ β * (1 / (ε ^ β) ^ 2) := by
      dsimp only [c]
      rw [Real.div_rpow h1ρ_pos.le (sq_nonneg _),
        ← Real.rpow_natCast_mul hε.le,
        ← Real.rpow_mul_natCast hε.le,
        mul_comm ((2 : ℕ) : ℝ) β,
        div_eq_mul_one_div]
    have hcoeff_le1 : ρ * (1 - ρ) ^ β ≤ 1 := by
      have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith [hρ.1]
      have hrpow_le1 : (1 - ρ) ^ β ≤ 1 := Real.rpow_le_one h1ρ_pos.le h1ρ_le1 hβ_pos.le
      nlinarith [hρ.1, hρ.2, Real.rpow_nonneg h1ρ_pos.le β]
    have hA_sq : A ^ 2 = (Real.exp (C * (1 + 1 / T'))) ^ 2 *
        ‖restrictControl κ hH.1 (S.realOperator T' v₀)‖ ^ 2 := mul_pow _ _ _
    have hfactor : ρ * ((1 - ρ) ^ β * (1 / (ε ^ β) ^ 2)) * (Real.exp (C * (1 + 1 / T'))) ^ 2 ≤
        ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 := by
      rw [div_pow]
      have h1 : (1 / (ε ^ β) ^ 2) * (Real.exp (C * (1 + 1 / T'))) ^ 2 =
          (Real.exp (C * (1 + 1 / T'))) ^ 2 / (ε ^ β) ^ 2 := by ring
      calc ρ * ((1 - ρ) ^ β * (1 / (ε ^ β) ^ 2)) * (Real.exp (C * (1 + 1 / T'))) ^ 2
          = (ρ * (1 - ρ) ^ β) * ((Real.exp (C * (1 + 1 / T'))) ^ 2 / (ε ^ β) ^ 2) := by
            rw [← h1]; ring
        _ ≤ 1 * ((Real.exp (C * (1 + 1 / T'))) ^ 2 / (ε ^ β) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff_le1 (by positivity)
        _ = (Real.exp (C * (1 + 1 / T'))) ^ 2 / (ε ^ β) ^ 2 := one_mul _
    calc ρ * p₁
        = (ρ * ((1 - ρ) ^ β * (1 / (ε ^ β) ^ 2)) * (Real.exp (C * (1 + 1 / T'))) ^ 2) *
            ‖restrictControl κ hH.1 (S.realOperator T' v₀)‖ ^ 2 := by
          dsimp only [p₁]; rw [hc_rpow, hA_sq]; ring
      _ ≤ ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 *
            ‖restrictControl κ hH.1 (S.realOperator T' v₀)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
  have hterm2_eq : (1 - ρ) * p₂ = ε ^ 2 * ‖v₀‖ ^ 2 := by
    dsimp only [p₂, c, B]
    field_simp [h1ρ_pos.ne', hε.ne']
  calc ‖S.realOperator T' v₀‖ ^ 2
      ≤ (A ^ 2) ^ ρ * (B ^ 2) ^ (1 - ρ) := hsq1
    _ = p₁ ^ ρ * p₂ ^ (1 - ρ) := hgeom
    _ ≤ ρ * p₁ + (1 - ρ) * p₂ := hyoung
    _ ≤ ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 *
          ‖restrictControl κ hH.1 (S.realOperator T' v₀)‖ ^ 2 +
          ε ^ 2 * ‖v₀‖ ^ 2 := by linarith

/-! ### HUM Variational Bilinear Form, Quadratic Functional, and Minimizer (`\eqref{eqq19}`) -/

/-- The continuous symmetric bilinear form associated with the HUM functional (`Section 4`,
line 688):
$$B_{\epsilon, K}(v_0, z_0) = K^2 \langle S(T - \tau) v_0, S(T - \tau) z_0 \rangle_{L^2(\omega)} +
\epsilon^2 \langle v_0, z_0 \rangle_{L^2(0, 1)}.$$ -/
def humBilinearForm (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) : L2Unit →L[ℝ] L2Unit →L[ℝ] ℝ :=
  let L_obs : L2Unit →L[ℝ] L2Control κ := (restrictControl κ hκ).comp (S.realOperator (T - τ))
  (K ^ 2) • ((innerSL ℝ).bilinearComp L_obs L_obs) + (ε ^ 2) • (innerSL ℝ)

/-- Evaluation formula for `humBilinearForm`. -/
@[simp]
theorem humBilinearForm_apply (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) (v₀ z₀ : L2Unit) :
    humBilinearForm S κ hκ T τ K ε v₀ z₀ =
      K ^ 2 * ⟪restrictControl κ hκ (S.realOperator (T - τ) v₀),
        restrictControl κ hκ (S.realOperator (T - τ) z₀)⟫_ℝ +
        ε ^ 2 * ⟪v₀, z₀⟫_ℝ := by
  simp only [humBilinearForm, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rfl

/-- Symmetry of `humBilinearForm`. -/
theorem humBilinearForm_symm (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) (v₀ z₀ : L2Unit) :
    humBilinearForm S κ hκ T τ K ε v₀ z₀ = humBilinearForm S κ hκ T τ K ε z₀ v₀ := by
  simp only [humBilinearForm_apply, real_inner_comm]

/-- Coercivity of `humBilinearForm` on $L^2(0, 1)$ whenever $\epsilon \ne 0$. -/
theorem humBilinearForm_isCoercive (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    IsCoercive (humBilinearForm S κ hκ T τ K ε) := by
  refine ⟨ε ^ 2, sq_pos_of_ne_zero hε, fun v₀ ↦ ?_⟩
  rw [humBilinearForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sq]
  have h1 : 0 ≤ K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v₀)‖ ^ 2 := by positivity
  linarith

/-- The HUM quadratic functional $\mathcal{J}_{\epsilon, K} : L^2(0, 1) \to \mathbb{R}$
(`Section 4`, line 688):
$$\mathcal{J}_{\epsilon, K}(v_0) = \frac{K^2}{2} \|S(T - \tau) v_0\|_{L^2(\omega)}^2 +
\frac{\epsilon^2}{2} \|v_0\|_{L^2(0, 1)}^2 + \langle y_0, S(T) v_0 \rangle_{L^2(0, 1)}.$$ -/
def humFunctional (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) (y₀ v₀ : L2Unit) : ℝ :=
  (1 / 2) * humBilinearForm S κ hκ T τ K ε v₀ v₀ + ⟪y₀, S.realOperator T v₀⟫_ℝ

/-- Expansion of `humFunctional` in norms and inner products (`Section 4`, line 688). -/
theorem humFunctional_eq (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) (y₀ v₀ : L2Unit) :
    humFunctional S κ hκ T τ K ε y₀ v₀ =
      (K ^ 2 / 2) * ‖restrictControl κ hκ (S.realOperator (T - τ) v₀)‖ ^ 2 +
        (ε ^ 2 / 2) * ‖v₀‖ ^ 2 + ⟪y₀, S.realOperator T v₀⟫_ℝ := by
  simp only [humFunctional, humBilinearForm_apply, real_inner_self_eq_norm_sq]
  ring

/-- Coercivity lower bound on $\mathcal{J}_{\epsilon, K}$ (`Section 4`, lines 694–698): when
$K = \epsilon^{-\beta} e^{\mathcal{C}(1 + \frac{1}{T - \tau})}$, applying `Lemma 4.1` on
horizon $T - \tau > 0$ together with global $L^2(0, 1)$ contraction dissipation on $[T - \tau, T]$
yields $\mathcal{J}_{\epsilon, K}(v_0) \ge \frac{\epsilon^2}{4}\|v_0\|^2 - \|y_0\|^2$. -/
theorem humFunctional_coercive {κ T τ C β ε : ℝ}
    {S : TauCeti.Semigroups.ContractionSemigroup L2Unit}
    (hκ : κ ∈ Ioo 0 1) (hτ : IsImpulseHorizon T τ) (hε : 0 < ε)
    (hobs_sq : ∀ (T' : ℝ), 0 < T' → ∀ v₀ : L2Unit,
      ‖S.realOperator T' v₀‖ ^ 2 ≤
        ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 *
          ‖restrictControl κ hκ (S.realOperator T' v₀)‖ ^ 2 +
          ε ^ 2 * ‖v₀‖ ^ 2)
    (y₀ v₀ : L2Unit) :
    let K := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
    (ε ^ 2 / 4) * ‖v₀‖ ^ 2 - ‖y₀‖ ^ 2 ≤ humFunctional S κ hκ T τ K ε y₀ v₀ := by
  dsimp only
  set K : ℝ := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
  have hdiss : ‖S.realOperator T v₀‖ ^ 2 ≤ ‖S.realOperator (T - τ) v₀‖ ^ 2 := by
    have hle := norm_semigroup_antitone S v₀ hτ.sub_pos.le hτ.pos.le (by linarith [hτ.1])
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hobs_Tτ := hobs_sq (T - τ) hτ.sub_pos v₀
  have hB_ge : ‖S.realOperator T v₀‖ ^ 2 ≤ humBilinearForm S κ hκ T τ K ε v₀ v₀ := by
    rw [humBilinearForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith
  have hinner_ge : -(‖y₀‖ ^ 2 + (1 / 4) * ‖S.realOperator T v₀‖ ^ 2) ≤
      ⟪y₀, S.realOperator T v₀⟫_ℝ := by
    have habs := abs_real_inner_le_norm y₀ (S.realOperator T v₀)
    have hcs : ‖y₀‖ * ‖S.realOperator T v₀‖ ≤ ‖y₀‖ ^ 2 + (1 / 4) * ‖S.realOperator T v₀‖ ^ 2 := by
      have : 0 ≤ (‖y₀‖ - (1 / 2) * ‖S.realOperator T v₀‖) ^ 2 := sq_nonneg _
      linarith
    have hneg := neg_le_of_abs_le habs
    linarith
  have hB_diag : humBilinearForm S κ hκ T τ K ε v₀ v₀ =
      K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v₀)‖ ^ 2 + ε ^ 2 * ‖v₀‖ ^ 2 := by
    rw [humBilinearForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hK_nn : 0 ≤ K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v₀)‖ ^ 2 := by positivity
  rw [humFunctional]
  linarith

/-- Unique minimizer $\tilde{v}_0 \in L^2(0, 1)$ of the HUM functional $\mathcal{J}_{\epsilon, K}$,
constructed via the Lax–Milgram theorem (`IsCoercive.solutionOfInner`). -/
def humMinimizer (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) (hε : ε ≠ 0) (y₀ : L2Unit) : L2Unit :=
  (humBilinearForm_isCoercive S κ hκ T τ K hε).solutionOfInner (-(S.realOperator T y₀))

/-- Euler–Lagrange optimality condition (`\eqref{eqq1}`, line 705): for every $z_0 \in L^2(0, 1)$,
the canonical degenerate Robin semigroup $S = (e^{t\mathcal{A}})_{t \ge 0}$ satisfies
$$K^2 \langle S(T - \tau) \tilde{v}_0, S(T - \tau) z_0 \rangle_{L^2(\omega)} +
\epsilon^2 \langle \tilde{v}_0, z_0 \rangle_{L^2(0, 1)} +
\langle y_0, S(T) z_0 \rangle_{L^2(0, 1)} = 0.$$ -/
theorem humMinimizer_euler_lagrange {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) {T τ : ℝ} (_hτ : IsImpulseHorizon T τ)
    (K : ℝ) {ε : ℝ} (hε : ε ≠ 0) (y₀ z₀ : L2Unit) :
    let S := degenerateRobinSemigroup hα hβ hβ₁
    let v_min := humMinimizer S κ hκ T τ K ε hε y₀
    K ^ 2 * ⟪restrictControl κ hκ (S.realOperator (T - τ) v_min),
      restrictControl κ hκ (S.realOperator (T - τ) z₀)⟫_ℝ +
      ε ^ 2 * ⟪v_min, z₀⟫_ℝ + ⟪y₀, S.realOperator T z₀⟫_ℝ = 0 := by
  dsimp only [humMinimizer]
  set S := degenerateRobinSemigroup hα hβ hβ₁
  have hlm := (humBilinearForm_isCoercive S κ hκ T τ K hε).apply_solutionOfInner_eq_inner
    (-(S.realOperator T y₀)) z₀
  rw [humBilinearForm_apply, inner_neg_left,
    degenerateRobinSemigroup_inner_eq hα hβ hβ₁ T y₀ z₀] at hlm
  linarith

/-- Global minimization property (`\eqref{eqq19}`, line 701):
$\mathcal{J}_{\epsilon, K}(\tilde{v}_0) =
\min_{v_0 \in L^2(0, 1)} \mathcal{J}_{\epsilon, K}(v_0)$. -/
theorem humFunctional_minimized {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) {T τ : ℝ} (hτ : IsImpulseHorizon T τ)
    (K : ℝ) {ε : ℝ} (hε : ε ≠ 0) (y₀ v₀ : L2Unit) :
    let S := degenerateRobinSemigroup hα hβ hβ₁
    humFunctional S κ hκ T τ K ε y₀ (humMinimizer S κ hκ T τ K ε hε y₀) ≤
      humFunctional S κ hκ T τ K ε y₀ v₀ := by
  dsimp only
  set S := degenerateRobinSemigroup hα hβ hβ₁
  set v_min := humMinimizer S κ hκ T τ K ε hε y₀
  set w := v₀ - v_min
  have hv₀_eq : v₀ = v_min + w := by dsimp only [w]; abel
  have hB_exp : humBilinearForm S κ hκ T τ K ε (v_min + w) (v_min + w) =
      humBilinearForm S κ hκ T τ K ε v_min v_min +
        2 * humBilinearForm S κ hκ T τ K ε v_min w +
        humBilinearForm S κ hκ T τ K ε w w := by
    simp only [map_add, add_apply, humBilinearForm_symm S κ hκ T τ K ε w v_min]
    ring
  have hel : humBilinearForm S κ hκ T τ K ε v_min w + ⟪y₀, S.realOperator T w⟫_ℝ = 0 := by
    rw [humBilinearForm_apply]
    exact humMinimizer_euler_lagrange hα hβ hβ₁ κ hκ hτ K hε y₀ w
  have hB_nn : 0 ≤ humBilinearForm S κ hκ T τ K ε w w :=
    (humBilinearForm_isCoercive S κ hκ T τ K hε).apply_self_nonneg w
  rw [hv₀_eq, humFunctional, humFunctional, hB_exp, map_add, inner_add_right]
  linarith

/-! ### Impulse Control Synthesis, Duality Identity, and Energy Bound
(`\eqref{eqq2}`–`\eqref{eqq9}`) -/

/-- The HUM impulse control $f(\cdot, \tau) = K^2 S(T - \tau) \tilde{v}_0|_{\omega} \in L^2(\omega)$
(`Section 4`, line 727). -/
def humImpulseControl (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ K ε : ℝ) (hε : ε ≠ 0) (y₀ : L2Unit) : L2Control κ :=
  (K ^ 2) • restrictControl κ hκ
    (S.realOperator (T - τ) (humMinimizer S κ hκ T τ K ε hε y₀))

/-- Adjoint duality identity (`\eqref{eqq2}`–`\eqref{eqq3}`, lines 725–730): under the impulse
control $f = K^2 \tilde{v}(\cdot, T - \tau)$, the mild state at time $T$ satisfies
$y(T) = -\epsilon^2 \tilde{v}_0$. -/
theorem impulsiveMildState_humImpulseControl {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) {T τ : ℝ} (hτ : IsImpulseHorizon T τ)
    (K : ℝ) {ε : ℝ} (hε : ε ≠ 0) (y₀ : L2Unit) :
    let S := degenerateRobinSemigroup hα hβ hβ₁
    impulsiveMildState S κ hκ τ (humImpulseControl S κ hκ T τ K ε hε y₀) T y₀ =
      -(ε ^ 2 • humMinimizer S κ hκ T τ K ε hε y₀) := by
  dsimp only
  set S := degenerateRobinSemigroup hα hβ hβ₁
  rw [eq_neg_iff_add_eq_zero]
  refine ext_inner_right ℝ fun z₀ ↦ ?_
  rw [inner_zero_left, impulsiveMildState_of_le S κ hκ hτ.2.le,
    inner_add_left, inner_add_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have h1 : ⟪S.realOperator T y₀, z₀⟫_ℝ = ⟪y₀, S.realOperator T z₀⟫_ℝ :=
    degenerateRobinSemigroup_inner_eq hα hβ hβ₁ T y₀ z₀
  have h2 : ⟪S.realOperator (T - τ) (extendControl κ hκ
      (humImpulseControl S κ hκ T τ K ε hε y₀)), z₀⟫_ℝ =
      K ^ 2 * ⟪restrictControl κ hκ
        (S.realOperator (T - τ) (humMinimizer S κ hκ T τ K ε hε y₀)),
        restrictControl κ hκ (S.realOperator (T - τ) z₀)⟫_ℝ := by
    rw [degenerateRobinSemigroup_inner_eq hα hβ hβ₁ (T - τ), inner_extendControl_left]
    dsimp only [humImpulseControl]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    rfl
  rw [h1, h2]
  have hel := humMinimizer_euler_lagrange hα hβ hβ₁ κ hκ hτ K hε y₀ z₀
  dsimp only at hel
  linarith

/-- Combined control-and-terminal-state energy inequality (`\eqref{eqq4}`–`\eqref{eqq9}`, lines
732–748):
$$\frac{1}{K^2} \|f(\cdot, \tau)\|_{L^2(\omega)}^2 + \frac{1}{\epsilon^2} \|y(T)\|_{L^2(0, 1)}^2
\le \|y_0\|_{L^2(0, 1)}^2.$$ -/
theorem hum_energy_bound {α κ β₀ β₁ T τ C β ε : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0)
    (hκ : κ ∈ Ioo 0 1) (hτ : IsImpulseHorizon T τ) (hε : 0 < ε)
    (hobs_sq : ∀ (T' : ℝ), 0 < T' → ∀ v₀ : L2Unit,
      ‖(degenerateRobinSemigroup hα hβ hβ₁).realOperator T' v₀‖ ^ 2 ≤
        ((Real.exp (C * (1 + 1 / T'))) / ε ^ β) ^ 2 *
          ‖restrictControl κ hκ
            ((degenerateRobinSemigroup hα hβ hβ₁).realOperator T' v₀)‖ ^ 2 +
          ε ^ 2 * ‖v₀‖ ^ 2)
    (y₀ : L2Unit) :
    let S := degenerateRobinSemigroup hα hβ hβ₁
    let K := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
    let f := humImpulseControl S κ hκ T τ K ε hε.ne' y₀
    let yT := impulsiveMildState S κ hκ τ f T y₀
    (1 / K ^ 2) * ‖f‖ ^ 2 + (1 / ε ^ 2) * ‖yT‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
  dsimp only
  set S := degenerateRobinSemigroup hα hβ hβ₁
  set K : ℝ := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
  have hK_pos : 0 < K := by positivity
  set v_min := humMinimizer S κ hκ T τ K ε hε.ne' y₀
  set f := humImpulseControl S κ hκ T τ K ε hε.ne' y₀
  set yT := impulsiveMildState S κ hκ τ f T y₀
  -- Step 1 (`\eqref{eqq4}`): set `z₀ = v_min` in `\eqref{eqq1}` and apply Young's inequality.
  have hel := humMinimizer_euler_lagrange hα hβ hβ₁ κ hκ hτ K hε.ne' y₀ v_min
  dsimp only at hel
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hel
  have hyoung : -⟪y₀, S.realOperator T v_min⟫_ℝ ≤
      (1 / 2) * ‖y₀‖ ^ 2 + (1 / 2) * ‖S.realOperator T v_min‖ ^ 2 := by
    have habs := abs_real_inner_le_norm y₀ (S.realOperator T v_min)
    have hcs : ‖y₀‖ * ‖S.realOperator T v_min‖ ≤
        (1 / 2) * ‖y₀‖ ^ 2 + (1 / 2) * ‖S.realOperator T v_min‖ ^ 2 := by
      have : 0 ≤ (‖y₀‖ - ‖S.realOperator T v_min‖) ^ 2 := sq_nonneg _
      linarith
    have hneg := neg_le_of_abs_le habs
    linarith
  have heqq4 : K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v_min)‖ ^ 2 +
      ε ^ 2 * ‖v_min‖ ^ 2 ≤ (1 / 2) * ‖y₀‖ ^ 2 + (1 / 2) * ‖S.realOperator T v_min‖ ^ 2 := by
    linarith
  -- Step 2 (`\eqref{eqq8}`): combine `Lemma 4.1` at `T - τ` with `Lemma 3.1` dissipation.
  have hdiss : ‖S.realOperator T v_min‖ ^ 2 ≤ ‖S.realOperator (T - τ) v_min‖ ^ 2 := by
    have hle := norm_semigroup_antitone S v_min hτ.sub_pos.le hτ.pos.le (by linarith [hτ.1])
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have heqq8 : ‖S.realOperator T v_min‖ ^ 2 ≤
      K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v_min)‖ ^ 2 +
        ε ^ 2 * ‖v_min‖ ^ 2 :=
    hdiss.trans (hobs_sq (T - τ) hτ.sub_pos v_min)
  have hsum_le : K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v_min)‖ ^ 2 +
      ε ^ 2 * ‖v_min‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by linarith
  -- Step 3 (`\eqref{eqq9}`): rewrite in terms of `‖f‖` and `‖yT‖`.
  have hf_norm : ‖f‖ ^ 2 =
      K ^ 4 * ‖restrictControl κ hκ (S.realOperator (T - τ) v_min)‖ ^ 2 := by
    dsimp only [f, humImpulseControl, v_min]
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg K)]
    ring
  have hyT_norm : ‖yT‖ ^ 2 = ε ^ 4 * ‖v_min‖ ^ 2 := by
    have hyT_eq : yT = -(ε ^ 2 • v_min) :=
      impulsiveMildState_humImpulseControl hα hβ hβ₁ κ hκ hτ K hε.ne' y₀
    rw [hyT_eq, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
    ring
  have hlhs_eq : (1 / K ^ 2) * ‖f‖ ^ 2 + (1 / ε ^ 2) * ‖yT‖ ^ 2 =
      K ^ 2 * ‖restrictControl κ hκ (S.realOperator (T - τ) v_min)‖ ^ 2 +
        ε ^ 2 * ‖v_min‖ ^ 2 := by
    rw [hf_norm, hyT_norm]
    field_simp [hK_pos.ne', hε.ne']
  rw [hlhs_eq]
  exact hsum_le

/-! ### Main Impulse Controllability & Cost Theorem (`Theorem 4.1`, `\label{thm1}`)
and `Remark 1` -/

/-- Main null approximate impulse controllability and cost bound: for $\alpha \in (0, 1)$,
$\kappa \in (0, 1)$, $\beta_0 \beta_1 \ge 0$ with $\beta_1 \ne 0$, and $0 < \tau < T$, the
canonical degenerate Robin contraction semigroup $S = (e^{t\mathcal{A}})_{t \ge 0}$ is null
approximately impulse controllable at time $T$, and for every $\epsilon > 0$ the cost of null
approximate impulse control satisfies
$$\mathcal{P}(T, \epsilon) \le
\frac{1}{\epsilon^\beta} e^{\mathcal{C}\left(1 + \frac{1}{T - \tau}\right)}.$$ -/
theorem null_approx_impulse_controllable_and_cost_le {α κ β₀ β₁ T τ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁)
    (hτ : IsImpulseHorizon T τ) :
    IsNullApproxImpulseControllable (degenerateRobinSemigroup hα hH.2.1 hH.2.2) κ hH.1 T τ ∧
      ∃ C > (0 : ℝ), ∃ β > (0 : ℝ), ∀ ε > (0 : ℝ),
        impulseControlCost (degenerateRobinSemigroup hα hH.2.1 hH.2.2) κ hH.1 T τ ε ≤
          (1 / ε ^ β) * Real.exp (C * (1 + 1 / (T - τ))) := by
  set S := degenerateRobinSemigroup hα hH.2.1 hH.2.2
  obtain ⟨C, hC, β, hβ, hobs_sq⟩ := young_observability_sq hα hH
  have hadm : ∀ {ε : ℝ} (hε : 0 < ε) (y₀ : L2Unit),
      let K := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
      let f := humImpulseControl S κ hH.1 T τ K ε hε.ne' y₀
      ‖impulsiveMildState S κ hH.1 τ f T y₀‖ ≤ ε * ‖y₀‖ ∧ ‖f‖ ≤ K * ‖y₀‖ := by
    intro ε hε y₀
    dsimp only
    set K : ℝ := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
    have hK_pos : 0 < K := by positivity
    set f := humImpulseControl S κ hH.1 T τ K ε hε.ne' y₀
    set yT := impulsiveMildState S κ hH.1 τ f T y₀
    have heng := hum_energy_bound hα hH.2.1 hH.2.2 hH.1 hτ hε (hobs_sq ε hε) y₀
    dsimp only at heng
    have hyT_sq : ‖yT‖ ^ 2 ≤ (ε * ‖y₀‖) ^ 2 := by
      have h1 : (1 / ε ^ 2) * ‖yT‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
        have : 0 ≤ (1 / K ^ 2) * ‖f‖ ^ 2 := by positivity
        linarith
      calc ‖yT‖ ^ 2
          = ε ^ 2 * ((1 / ε ^ 2) * ‖yT‖ ^ 2) := by field_simp [hε.ne']
        _ ≤ ε ^ 2 * ‖y₀‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
        _ = (ε * ‖y₀‖) ^ 2 := by ring
    have hf_sq : ‖f‖ ^ 2 ≤ (K * ‖y₀‖) ^ 2 := by
      have h1 : (1 / K ^ 2) * ‖f‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
        have : 0 ≤ (1 / ε ^ 2) * ‖yT‖ ^ 2 := by positivity
        linarith
      calc ‖f‖ ^ 2
          = K ^ 2 * ((1 / K ^ 2) * ‖f‖ ^ 2) := by field_simp [hK_pos.ne']
        _ ≤ K ^ 2 * ‖y₀‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg K)
        _ = (K * ‖y₀‖) ^ 2 := by ring
    refine ⟨?_, ?_⟩
    · exact abs_le_of_sq_le_sq' hyT_sq (by positivity) |>.2
    · exact abs_le_of_sq_le_sq' hf_sq (by positivity) |>.2
  refine ⟨fun ε hε y₀ ↦ ⟨_, (hadm hε y₀).1⟩, C, hC, β, hβ, fun ε hε ↦ ?_⟩
  set K : ℝ := (Real.exp (C * (1 + 1 / (T - τ)))) / ε ^ β
  have hK_nn : 0 ≤ K := by positivity
  rw [impulseControlCost_def, show (1 / ε ^ β) * Real.exp (C * (1 + 1 / (T - τ))) = K by
    dsimp only [K]; ring]
  refine Real.sSup_le ?_ hK_nn
  rintro _ ⟨y₀, hy₀_norm, rfl⟩
  have hy₀_mem : ‖y₀‖ = 1 := hy₀_norm
  set f := humImpulseControl S κ hH.1 T τ K ε hε.ne' y₀
  have hf_adm : f ∈ admissibleImpulseControls S κ hH.1 T τ ε y₀ := by
    rw [mem_admissibleImpulseControls_iff]
    exact (hadm hε y₀).1
  have hf_norm : ‖f‖ ≤ K := by
    have h1 := (hadm hε y₀).2
    rwa [hy₀_mem, mul_one] at h1
  have hbdd : BddBelow ((fun h : L2Control κ ↦ ‖h‖) ''
      admissibleImpulseControls S κ hH.1 T τ ε y₀) :=
    ⟨0, by rintro _ ⟨h, _, rfl⟩; exact norm_nonneg h⟩
  exact (csInf_le hbdd ⟨f, hf_adm, rfl⟩).trans hf_norm

/-- `Remark 1` (lines 675–679): when the range $\mathcal{R}(e^{T\mathcal{A}})$ of the semigroup at
time $T$ is dense in $L^2(0, 1)$, null approximate impulse controllability implies general
approximate impulse controllability to any target state $y_T \in L^2(0, 1)$:
1. for every nonzero initial state $y_0 \ne 0$, every target $y_T \in L^2(0, 1)$, and every
   $\epsilon > 0$, there exists $h \in L^2(\omega)$ with $\|y(T) - y_T\|_{L^2(0, 1)} \le
   \epsilon \|y_0\|_{L^2(0, 1)}$;
2. for every $y_0, y_T \in L^2(0, 1)$ and every tolerance $\delta > 0$, there exists
   $h \in L^2(\omega)$ with $\|y(T) - y_T\|_{L^2(0, 1)} \le \delta$. -/
theorem approx_impulse_controllable_of_denseRange
    {S : TauCeti.Semigroups.ContractionSemigroup L2Unit}
    {κ : ℝ} {hκ : κ ∈ Ioo 0 1} {T τ : ℝ} (hτ : IsImpulseHorizon T τ)
    (hnull : IsNullApproxImpulseControllable S κ hκ T τ)
    (hdense : DenseRange (S.realOperator T)) :
    (∀ y₀ : L2Unit, y₀ ≠ 0 → ∀ yT : L2Unit, ∀ ε : ℝ, 0 < ε →
      ∃ h : L2Control κ, ‖impulsiveMildState S κ hκ τ h T y₀ - yT‖ ≤ ε * ‖y₀‖) ∧
    (∀ y₀ yT : L2Unit, ∀ δ : ℝ, 0 < δ →
      ∃ h : L2Control κ, ‖impulsiveMildState S κ hκ τ h T y₀ - yT‖ ≤ δ) := by
  have hgen : ∀ y₀ yT : L2Unit, ∀ δ : ℝ, 0 < δ →
      ∃ h : L2Control κ, ‖impulsiveMildState S κ hκ τ h T y₀ - yT‖ ≤ δ := by
    intro y₀ yT δ hδ
    obtain ⟨w₀, hw₀⟩ := Metric.mem_closure_range_iff.mp (hdense yT) (δ / 2) (half_pos hδ)
    have hw₀_dist : ‖S.realOperator T w₀ - yT‖ < δ / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hw₀
    set ε₁ : ℝ := (δ / 2) / (‖y₀ - w₀‖ + 1)
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨h, hh⟩ := hnull ε₁ hε₁_pos (y₀ - w₀)
    refine ⟨h, ?_⟩
    have hstate_eq : impulsiveMildState S κ hκ τ h T y₀ - yT =
        impulsiveMildState S κ hκ τ h T (y₀ - w₀) + (S.realOperator T w₀ - yT) := by
      rw [impulsiveMildState_of_le S κ hκ hτ.2.le,
        impulsiveMildState_of_le S κ hκ hτ.2.le, map_sub]
      abel
    have hbound1 : ‖impulsiveMildState S κ hκ τ h T (y₀ - w₀)‖ ≤ δ / 2 := by
      calc ‖impulsiveMildState S κ hκ τ h T (y₀ - w₀)‖
          ≤ ε₁ * ‖y₀ - w₀‖ := hh
        _ ≤ ε₁ * (‖y₀ - w₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε₁_pos.le
        _ = δ / 2 := div_mul_cancel₀ _ (by positivity)
    calc ‖impulsiveMildState S κ hκ τ h T y₀ - yT‖
        = ‖impulsiveMildState S κ hκ τ h T (y₀ - w₀) + (S.realOperator T w₀ - yT)‖ := by
          rw [hstate_eq]
      _ ≤ ‖impulsiveMildState S κ hκ τ h T (y₀ - w₀)‖ + ‖S.realOperator T w₀ - yT‖ :=
          norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hbound1 hw₀_dist.le
      _ = δ := add_halves δ
  refine ⟨fun y₀ hy₀ yT ε hε ↦ hgen y₀ yT (ε * ‖y₀‖) (mul_pos hε (norm_pos_iff.mpr hy₀)), hgen⟩

/-- Unconditional `Remark 1` (lines 675–679) for `degenerateRobinSemigroup`: combining
`Theorem 4.1` (`null_approx_impulse_controllable_and_cost_le`) with the dense range of
$e^{T\mathcal{A}}$ (`degenerateRobinSemigroup_denseRange`) yields general approximate impulse
controllability to any target state $y_T \in L^2(0, 1)$. -/
theorem degenerateRobin_approx_impulse_controllable {α κ β₀ β₁ T τ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁)
    (hτ : IsImpulseHorizon T τ) :
    (∀ y₀ : L2Unit, y₀ ≠ 0 → ∀ yT : L2Unit, ∀ ε : ℝ, 0 < ε →
      ∃ h : L2Control κ,
        ‖impulsiveMildState (degenerateRobinSemigroup hα hH.2.1 hH.2.2) κ hH.1 τ h T y₀ - yT‖ ≤
          ε * ‖y₀‖) ∧
    (∀ y₀ yT : L2Unit, ∀ δ : ℝ, 0 < δ →
      ∃ h : L2Control κ,
        ‖impulsiveMildState (degenerateRobinSemigroup hα hH.2.1 hH.2.2) κ hH.1 τ h T y₀ - yT‖ ≤
          δ) :=
  approx_impulse_controllable_of_denseRange hτ
    (null_approx_impulse_controllable_and_cost_le hα hH hτ).1
    (degenerateRobinSemigroup_denseRange hα hH.2.1 hH.2.2 T)

/-! ### Joint Parameter Non-Vacuity Witness -/

/-- Joint consistency witness confirming that `IsDegeneracyRate`, `IsRobinControlHypothesis`, and
`IsImpulseHorizon` are simultaneously satisfied on concrete non-degenerate parameters
$(\alpha, \kappa, \beta_0, \beta_1, T, \tau) = (1/2, 1/2, 1, 1, 2, 1)$. -/
theorem exists_valid_impulse_control_params :
    ∃ α κ β₀ β₁ T τ : ℝ,
      IsDegeneracyRate α ∧ IsRobinControlHypothesis κ β₀ β₁ ∧ IsImpulseHorizon T τ := by
  refine ⟨1 / 2, 1 / 2, 1, 1, 2, 1, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2505_03663

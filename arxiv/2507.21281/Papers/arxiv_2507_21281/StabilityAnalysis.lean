module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardy Pinto, Tiago Roux Oliveira, Liu Hsu,
   "Sliding Mode Control for Uncertain Systems with Time-Varying Delays via Predictor Feedback
   and Super-Twisting Observer", arXiv:2507.21281, https://arxiv.org/abs/2507.21281. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Symmetric
public import PaperLib.Analysis.ODE.SqrtDissipation
public import PaperLib.Optimization.SlidingMode.FiniteTimeLyapunov
public import Papers.arxiv_2507_21281.PredictorDifferentiation
public import Papers.arxiv_2507_21281.SlidingModeControl

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Stability Analysis: Finite-Time Sliding Mode and Closed-Loop Asymptotic Convergence

Formalization of Section 4.2 (`Stability Analysis`, Eqs. (35)–(47), Theorem 1, and Corollary 1)
and the Lyapunov-design / affine-uncertainty extensions (`main.tex` lines 405, 580, 624) of Pinto,
Oliveira, and Hsu (`arXiv:2507.21281`) under standard Lean axioms:

1. **Sliding-mode Lyapunov function and Filippov dissipation (`slidingLyapunov`)**:
   quadratic sliding energy $V(s) = \frac{1}{2} \langle s, s \rangle$, exact derivative
   $\dot{V} = \langle s, s' \rangle$, canonical Filippov set-valued signum pairing
   $\|s\|_2 \le \langle s, v \rangle$ for $v \in \mathrm{Sgn}(s)$ (`ODE.euclideanSetValuedSgn`,
   `SlidingMode.norm_le_sum_abs`), and Razumikhin dissipation inequality
   $\dot{V} \le -\|s\|(\rho - \phi \bar{\delta}(1 + \bar{r})\|S_2\|\|e^{A_{22}\tau}D_2\|\|x\|)$
   (repaired Eqs. (35)–(45)).
2. **Locally AC finite-time reaching of the sliding manifold (`sliding_mode_finite_time_reaching`,
   Theorem 1)**: almost-everywhere differential-inequality
   comparison (`finite_time_zero_of_ac_ae_deriv_le_neg_sqrt`) for locally absolutely continuous
   trajectories (`ODE.IsAbsolutelyContinuousOn`) accommodating velocity corners at switching and
   reaching instants, proving that under the repaired switching gain
   $\rho \ge \phi \bar{\delta}(1 + \bar{r})\|S_2\|\|e^{A_{22}\tau}D_2\|\|x\| + \eta$ ($\eta > 0$,
   $\phi > 1$), the sliding variable $s(t)$ reaches and remains at $0$ within finite time
   $T = t_0 + \frac{2\sqrt{V(s(t_0))}}{\eta\sqrt{2}}$.
3. **Quadratic Lyapunov function, canonical spectral bounds, and Lyapunov existence**:
   Rayleigh and operator-norm bounds for `lyapunovQuad P₂ x̂₂ = x̂₂ᵀ P₂ x̂₂` via canonical
   `Matrix.IsHermitian.minEigenvalue` and `Matrix.IsHermitian.maxEigenvalue`
   (`PaperLib.Analysis.Matrix.HermitianInverse`), derivative identity
   $\dot{V}_2(\hat{x}_2) = -\|\hat{x}_2\|^2 + 2\langle \hat{x}_2, P_2 \zeta_2 \rangle$, and
   existence of $P_2 > 0$ solving $P_2 \bar{A}_{22} + \bar{A}_{22}^\top P_2 = -I$ from Hurwitz
   stability (`exists_posDef_lyapunov_of_isHurwitzStable`) and full-system controllability
   (`exists_lyapunov_of_isControllable_full`, `main.tex` lines 405 & 580).
4. **Closed-loop exponential convergence and affine-uncertainty ultimate boundedness**:
   exponential and asymptotic stabilization (`sliding_mode_asymptotic_stability`, Corollary 1,
   repaired Eq. (46)) for
   $\|\delta(x, t)\| \le \bar{\delta}\|x\|$, together with explicit exponential-to-ball and
   `Filter.limsup` ultimate boundedness (`lyapunovQuad_ultimatelyBounded_of_affine_uncertainty`,
   `main.tex` line 624) under affine uncertainty $\|\delta(x, t)\| \le \bar{\delta}_1\|x\| +
   \bar{\delta}_2$ via `ODE.sqrt_le_exp_add_div_of_ac_deriv_le_Icc`.

## Main declarations

- `slidingLyapunov`, `hasDerivAt_slidingLyapunov`,
  `norm_le_inner_of_mem_euclideanSetValuedSgn`, `lyapunov_sliding_deriv_le_of_filippov`,
  `lyapunov_sliding_deriv_le`, `lyapunov_sliding_deriv_le_neg_eta_norm`,
  `lyapunov_sliding_deriv_le_neg_sqrt`.
- `finite_time_zero_of_deriv_le_neg_sqrt`, `finite_time_zero_of_ac_ae_deriv_le_neg_sqrt`,
  `sliding_mode_finite_time_reaching`.
- `lyapunovQuad`, `lambdaMin_mul_norm_sq_le_lyapunovQuad`,
  `lyapunovQuad_le_lambdaMax_mul_norm_sq`, `norm_mulVecE_le_lambdaMax_mul_norm`,
  `hasDerivAt_lyapunovQuad_of_lyapunovEq`, `exists_posDef_lyapunov_of_isHurwitzStable`,
  `exists_lyapunov_of_isControllable_full`.
- `lyapunovQuad_sliding_deriv_le`, `exponential_decay_of_deriv_le_neg_mul`,
  `sliding_mode_asymptotic_stability`, `lyapunovQuad_ultimatelyBounded_of_affine_uncertainty`.

## Source correspondence

In `main.tex` (`arXiv:2507.21281`, Section 4.1–4.2, lines 405,
466–625):
- Lines 405 & 580: `exists_posDef_lyapunov_of_isHurwitzStable`,
  `exists_lyapunov_of_isControllable_full`.
- Theorem 1 (`\label{teo:mododeslizante}`, Eqs. (35)–(45)):
  `slidingLyapunov`, `norm_le_inner_of_mem_euclideanSetValuedSgn`,
  `lyapunov_sliding_deriv_le_of_filippov`, `lyapunov_sliding_deriv_le`,
  `lyapunov_sliding_deriv_le_neg_eta_norm`, `lyapunov_sliding_deriv_le_neg_sqrt`,
  `finite_time_zero_of_ac_ae_deriv_le_neg_sqrt`, `sliding_mode_finite_time_reaching`.
- Corollary 1 (`\label{crl:Corolario}`, Eq. (46)):
  `lyapunovQuad`, `lambdaMin_mul_norm_sq_le_lyapunovQuad`,
  `lyapunovQuad_le_lambdaMax_mul_norm_sq`, `norm_mulVecE_le_lambdaMax_mul_norm`,
  `lyapunovQuad_sliding_deriv_le`, `sliding_mode_asymptotic_stability`.
- Line 624 (affine parametric uncertainty relaxation):
  `lyapunovQuad_ultimatelyBounded_of_affine_uncertainty`.

## Formalization notes

In Theorem 1 (Eq. (35), line 489) and its proof (Eqs. (37), (42),
(43), lines 503, 523, 530), the factor `‖S₂‖` is omitted when bounding
`⟪s, S₂ ζ₂⟫ ≤ ‖s‖ ‖S₂‖ ‖ζ₂‖` (for instance, in Section 5, `S₂ = [-5]` has `‖S₂‖ = 5 ≠ 1`).
In Corollary 1 (Eq. (46), line 562) and its proof (line 597),
`x₁ = -S₂ x̂₂` is treated as implying `‖x‖ ≤ √(1 + ‖S₂‖²) ‖x̂₂‖`, omitting the predictor
residual `x̃₂ = x₂ - x̂₂` (`1 - q` factor). Both theorems incorporate the sharp repaired bounds.
-/

@[expose] public section

open Filter MeasureTheory Set WithLp
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2507_21281

/-! ### Section 4.2.1: Sliding-Mode Lyapunov Function and Dissipation Bounds (Eqs. 35–45) -/

section SlidingLyapunov

/-- Quadratic sliding-surface Lyapunov function `V(s) = ⟪s, s⟫ / 2` (line 499). -/
noncomputable def slidingLyapunov {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) : ℝ :=
  ⟪s, s⟫ / 2

theorem slidingLyapunov_def {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) :
    slidingLyapunov s = ⟪s, s⟫ / 2 := rfl

@[simp] lemma slidingLyapunov_zero {n₁ : Type*} [Fintype n₁] :
    slidingLyapunov (0 : EuclideanSpace ℝ n₁) = 0 := by simp [slidingLyapunov]

lemma slidingLyapunov_eq_norm_sq_div_two {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) :
    slidingLyapunov s = ‖s‖ ^ 2 / 2 := by rw [slidingLyapunov_def, real_inner_self_eq_norm_sq]

@[simp] lemma slidingLyapunov_nonneg {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) :
    0 ≤ slidingLyapunov s := by rw [slidingLyapunov_eq_norm_sq_div_two]; positivity

@[simp] lemma slidingLyapunov_eq_zero_iff {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) :
    slidingLyapunov s = 0 ↔ s = 0 := by rw [slidingLyapunov_eq_norm_sq_div_two]; simp

/-- Relation `‖s‖ = √(2 V(s))` between the Euclidean norm of `s` and `slidingLyapunov s`. -/
theorem norm_eq_sqrt_two_mul_slidingLyapunov {n₁ : Type*} [Fintype n₁]
    (s : EuclideanSpace ℝ n₁) :
    ‖s‖ = Real.sqrt (2 * slidingLyapunov s) := by
  rw [slidingLyapunov_eq_norm_sq_div_two, mul_div_cancel₀ _ two_ne_zero,
    Real.sqrt_sq (norm_nonneg s)]

/-- Time derivative of `V(s(t)) = ⟪s(t), s(t)⟫ / 2` along a differentiable trajectory `s(t)`:
`d/dt V(s(t)) = ⟪s(t), s'(t)⟫`. -/
theorem hasDerivAt_slidingLyapunov {n₁ : Type*} [Fintype n₁]
    {s : ℝ → EuclideanSpace ℝ n₁} {s' : EuclideanSpace ℝ n₁} {t : ℝ}
    (hs : HasDerivAt s s' t) :
    HasDerivAt (fun r ↦ slidingLyapunov (s r)) ⟪s t, s'⟫ t := by
  have hinner : HasDerivAt (fun r ↦ ⟪s r, s r⟫) (⟪s t, s'⟫ + ⟪s', s t⟫) t :=
    hs.inner ℝ hs
  have hdiv : HasDerivAt (fun r ↦ ⟪s r, s r⟫ / 2) ((⟪s t, s'⟫ + ⟪s', s t⟫) / 2) t :=
    hinner.div_const 2
  refine hdiv.congr_deriv ?_
  rw [real_inner_comm s' (s t)]
  ring

/-- Euclidean-to-`ℓ¹` dissipation inequality `‖s‖ ≤ ⟪s, v⟫` for any Filippov signum selection
`v ∈ ODE.euclideanSetValuedSgn s` (Eqs. (38)–(39)). -/
theorem norm_le_inner_of_mem_euclideanSetValuedSgn {n₁ : Type*} [Fintype n₁]
    {s v : EuclideanSpace ℝ n₁} (hv : v ∈ ODE.euclideanSetValuedSgn s) :
    ‖s‖ ≤ ⟪s, v⟫ := by
  rw [ODE.inner_of_mem_euclideanSetValuedSgn hv]
  exact SlidingMode.norm_le_sum_abs s

/-- Razumikhin-style upper bound on `V̇ = ⟪s, S₂ ζ₂ - ρ v⟫` for any Filippov signum selection
`v ∈ ODE.euclideanSetValuedSgn s` (repaired Eqs. (36)–(43)). -/
theorem lyapunov_sliding_deriv_le_of_filippov {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar ρ φ : ℝ}
    (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hρ : 0 ≤ ρ) {s v : EuclideanSpace ℝ n₁} (hv : v ∈ ODE.euclideanSetValuedSgn s)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ)
    (hdelay : ‖x (t - τ t)‖ ≤ φ * ‖x t‖) :
    ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ • v⟫ ≤
      -‖s‖ * (ρ - φ * deltaBar * (1 + rBar) * ‖S₂‖ *
        ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖) := by
  have hzeta := norm_zetaTwo_le_of_delayed_bound A₂₂ D₂ hτ hδ x t hdelay
  have hcs : ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t)⟫ ≤
      ‖s‖ * ‖mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t)‖ := real_inner_le_norm _ _
  have hS₂ := norm_mulVecE_le S₂ (zetaTwo A₂₂ D₂ τ δ x t)
  have hsign : ρ * ‖s‖ ≤ ρ * ⟪s, v⟫ :=
    mul_le_mul_of_nonneg_left (norm_le_inner_of_mem_euclideanSetValuedSgn hv) hρ
  have hterm1 :
      ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t)⟫ ≤
        ‖s‖ * (φ * deltaBar * (1 + rBar) * ‖S₂‖ *
          ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖) := by
    calc ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t)⟫
        ≤ ‖s‖ * (‖S₂‖ * ‖zetaTwo A₂₂ D₂ τ δ x t‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hS₂ (norm_nonneg s))
      _ ≤ ‖s‖ * (‖S₂‖ *
            (φ * deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzeta (norm_nonneg S₂))
            (norm_nonneg s)
      _ = _ := by ring
  rw [inner_sub_right, inner_smul_right]
  linarith

/-- Razumikhin-style upper bound on `V̇ = ⟪s, S₂ ζ₂ - ρ sign(s)⟫` (repaired Eqs. (36)–(43)):
under `IsAdmissibleDelay τ rBar`, `IsMatchedParamUncertainty δ deltaBar`, `0 ≤ ρ`, and
`‖x(t - τ(t))‖ ≤ φ ‖x(t)‖`,
`V̇ ≤ -‖s‖ * (ρ - φ * deltaBar * (1 + rBar) * ‖S₂‖ * ‖exp(τ(t) • A₂₂) * D₂‖ * ‖x(t)‖)`. -/
theorem lyapunov_sliding_deriv_le {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar ρ φ : ℝ}
    (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hρ : 0 ≤ ρ) (s : EuclideanSpace ℝ n₁)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ)
    (hdelay : ‖x (t - τ t)‖ ≤ φ * ‖x t‖) :
    ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ • vecSign s⟫ ≤
      -‖s‖ * (ρ - φ * deltaBar * (1 + rBar) * ‖S₂‖ *
        ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖) :=
  lyapunov_sliding_deriv_le_of_filippov A₂₂ D₂ S₂ hτ hδ hρ
    (vecSign_mem_euclideanSetValuedSgn s) x t hdelay

/-- Dissipation bound `V̇ ≤ -η ‖s‖` (Eq. (44), line 536) when the switching gain `ρ` satisfies
the repaired gain inequality (`eqn:expressao_rho`). -/
theorem lyapunov_sliding_deriv_le_neg_eta_norm {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar ρ φ η : ℝ}
    (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hφ : 0 ≤ φ) (hη : 0 ≤ η) (s : EuclideanSpace ℝ n₁)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ)
    (hdelay : ‖x (t - τ t)‖ ≤ φ * ‖x t‖)
    (hrho : φ * deltaBar * (1 + rBar) * ‖S₂‖ *
      ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖ + η ≤ ρ) :
    ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ • vecSign s⟫ ≤ -η * ‖s‖ := by
  have hnonneg : 0 ≤ φ * deltaBar * (1 + rBar) * ‖S₂‖ *
      ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖ := by
    have : 0 < deltaBar := hδ.1
    have : 0 < rBar := hτ.1
    positivity
  have hρ : 0 ≤ ρ := by linarith
  have hbound := lyapunov_sliding_deriv_le A₂₂ D₂ S₂ hτ hδ hρ s x t hdelay
  have hmul : ‖s‖ * η ≤
      ‖s‖ * (ρ - φ * deltaBar * (1 + rBar) * ‖S₂‖ *
        ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)
  linarith

/-- Square-root dissipation inequality `V̇ ≤ -(η √2) √V` (Eq. (45), line 541). -/
theorem lyapunov_sliding_deriv_le_neg_sqrt {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar ρ φ η : ℝ}
    (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hφ : 0 ≤ φ) (hη : 0 ≤ η) (s : EuclideanSpace ℝ n₁)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ)
    (hdelay : ‖x (t - τ t)‖ ≤ φ * ‖x t‖)
    (hrho : φ * deltaBar * (1 + rBar) * ‖S₂‖ *
      ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖ + η ≤ ρ) :
    ⟪s, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ • vecSign s⟫ ≤
      -(η * Real.sqrt 2) * Real.sqrt (slidingLyapunov s) := by
  have h1 := lyapunov_sliding_deriv_le_neg_eta_norm A₂₂ D₂ S₂ hτ hδ hφ hη s x t hdelay hrho
  rw [norm_eq_sqrt_two_mul_slidingLyapunov, Real.sqrt_mul (by norm_num)] at h1
  linarith

end SlidingLyapunov

/-! ### Section 4.2.2: Theorem 1 — Locally AC Finite-Time Reaching of the Sliding Manifold -/

section FiniteTimeReaching

private lemma ae_restrict_Ici_of_forall_Icc {P : ℝ → Prop} {t₀ : ℝ}
    (h : ∀ b ≥ t₀, ∀ᵐ t ∂volume.restrict (Icc t₀ b), P t) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), P t := by
  have hcov : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1) := by
    ext s
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hn⟩ ↦ hn.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (s - t₀)
    exact ⟨n, hs, by linarith⟩
  rw [hcov, ae_restrict_iUnion_iff]
  exact fun n ↦ h (t₀ + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Differential-inequality comparison principle for finite-time convergence: if `V : ℝ → ℝ`
is nonnegative and differentiable on `[t₀, ∞)` with `V'(t) ≤ -c √(V(t))` (`c > 0`), then
`V(t) = 0` for all `t ≥ t₀ + 2 √(V(t₀)) / c`. -/
theorem finite_time_zero_of_deriv_le_neg_sqrt {V V' : ℝ → ℝ} {t₀ c : ℝ}
    (hc : 0 < c)
    (hnonneg : ∀ t ≥ t₀, 0 ≤ V t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt V (V' t) t)
    (hineq : ∀ t ≥ t₀, V' t ≤ -c * Real.sqrt (V t)) :
    ∀ t ≥ t₀ + 2 * Real.sqrt (V t₀) / c, V t = 0 := by
  have hantitone : AntitoneOn V (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht₀ : t₀ ≤ t := interior_subset ht
    rw [(hderiv t ht₀).deriv]
    nlinarith [hineq t ht₀, Real.sqrt_nonneg (V t)]
  let T : ℝ := t₀ + 2 * Real.sqrt (V t₀) / c
  have hT_ge : t₀ ≤ T := by
    have : 0 ≤ Real.sqrt (V t₀) := Real.sqrt_nonneg _
    have : 0 ≤ 2 * Real.sqrt (V t₀) / c := by positivity
    linarith
  have hVT_zero : V T = 0 := by
    by_contra hne
    have hVT_pos : 0 < V T := lt_of_le_of_ne (hnonneg T hT_ge) (Ne.symm hne)
    have hpos_on : ∀ t ∈ Set.Icc t₀ T, 0 < V t := fun t ht ↦
      lt_of_lt_of_le hVT_pos (hantitone ht.1 hT_ge ht.2)
    let u : ℝ → ℝ := fun t ↦ Real.sqrt (V t) + (c / 2) * t
    have hu_deriv : ∀ t ∈ Set.Icc t₀ T,
        HasDerivAt u (V' t / (2 * Real.sqrt (V t)) + c / 2) t := by
      intro t ht
      have hsq : HasDerivAt (fun r ↦ Real.sqrt (V r)) (V' t / (2 * Real.sqrt (V t))) t := by
        simpa [div_eq_inv_mul, mul_comm] using (hderiv t ht.1).sqrt (hpos_on t ht).ne'
      exact hsq.add (by simpa using (hasDerivAt_id t).const_mul (c / 2))
    have hu_anti : AntitoneOn u (Set.Icc t₀ T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
        (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hu_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have hmem : t ∈ Set.Icc t₀ T := interior_subset ht
      rw [(hu_deriv t hmem).deriv]
      have hsp : 0 < Real.sqrt (V t) := Real.sqrt_pos.mpr (hpos_on t hmem)
      have hdiv_le : (V' t + c * Real.sqrt (V t)) / (2 * Real.sqrt (V t)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hineq t hmem.1]) (by positivity)
      rw [add_div] at hdiv_le
      have hcancel : (c * Real.sqrt (V t)) / (2 * Real.sqrt (V t)) = c / 2 := by
        field_simp [hsp.ne']
      linarith
    have hle := hu_anti ⟨le_rfl, hT_ge⟩ ⟨hT_ge, le_rfl⟩ hT_ge
    dsimp only [u] at hle
    have hcancel : (c / 2) * T = (c / 2) * t₀ + Real.sqrt (V t₀) := by
      dsimp only [T]
      field_simp [hc.ne']
    exact not_lt.mpr (by linarith : Real.sqrt (V T) ≤ 0) (Real.sqrt_pos.mpr hVT_pos)
  intro t ht
  exact le_antisymm (hVT_zero ▸ hantitone hT_ge (hT_ge.trans ht) ht) (hnonneg t (hT_ge.trans ht))

/-- Almost-everywhere finite-time extinction principle for locally absolutely continuous
nonnegative Lyapunov functions: if `V : ℝ → ℝ` is locally absolutely continuous on `[t₀, ∞)`,
nonnegative on `[t₀, ∞)`, and satisfies `deriv V t ≤ -c √(V(t))` almost everywhere on
`Set.Ici t₀` (`c > 0`), then `V(t) = 0` for all `t ≥ t₀ + 2 √(V(t₀)) / c`. -/
theorem finite_time_zero_of_ac_ae_deriv_le_neg_sqrt {V : ℝ → ℝ} {t₀ c : ℝ}
    (hc : 0 < c)
    (hV_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn V a b)
    (hnonneg : ∀ t ≥ t₀, 0 ≤ V t)
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv V t ≤ -c * Real.sqrt (V t)) :
    ∀ t ≥ t₀ + 2 * Real.sqrt (V t₀) / c, V t = 0 := by
  have hantitone : AntitoneOn V (Set.Ici t₀) := by
    intro a ha b hb hab
    have hae_nonpos : ∀ᵐ t ∂volume.restrict (Set.Icc a b), deriv V t ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (fun t (ht : t ∈ Set.Icc a b) ↦ ha.trans ht.1) hineq] with t ht
      nlinarith [Real.sqrt_nonneg (V t)]
    exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab (hV_ac a b ha hab)
      hae_nonpos
  let T : ℝ := t₀ + 2 * Real.sqrt (V t₀) / c
  have hT_ge : t₀ ≤ T := by
    have : 0 ≤ Real.sqrt (V t₀) := Real.sqrt_nonneg _
    have : 0 ≤ 2 * Real.sqrt (V t₀) / c := by positivity
    linarith
  have hVT_zero : V T = 0 := by
    by_contra hne
    have hVT_pos : 0 < V T := lt_of_le_of_ne (hnonneg T hT_ge) (Ne.symm hne)
    have hpos_on : ∀ t ∈ Set.Icc t₀ T, V T ≤ V t := fun t ht ↦
      hantitone ht.1 hT_ge ht.2
    have hsqrt_VT_pos : 0 < Real.sqrt (V T) := Real.sqrt_pos.mpr hVT_pos
    let K : ℝ := 1 / (2 * Real.sqrt (V T))
    have hsqrt_lip : LipschitzOnWith K.toNNReal Real.sqrt (Set.Ici (V T)) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun x ↦ 1 / (2 * Real.sqrt x)) (convex_Ici (V T))
        (fun x hx ↦ (Real.hasDerivAt_sqrt (lt_of_lt_of_le hVT_pos hx).ne').hasDerivWithinAt)
        fun x hx ↦ ?_
      have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_lt_of_le hVT_pos hx)
      change ‖1 / (2 * Real.sqrt x)‖₊ ≤ K.toNNReal
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_pos (by positivity), Real.coe_toNNReal K (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) zero_le_two)
    have hsqrt_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ Real.sqrt (V t)) t₀ T :=
      ODE.isAbsolutelyContinuousOn_comp_lipschitz hT_ge hsqrt_lip hpos_on
        (hV_ac t₀ T le_rfl hT_ge)
    have hlin_ac : ODE.IsAbsolutelyContinuousOn (fun t : ℝ ↦ (c / 2) * t) t₀ T :=
      ⟨fun _ ↦ c / 2, intervalIntegrable_const, fun t _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring⟩
    let u : ℝ → ℝ := fun t ↦ Real.sqrt (V t) + (c / 2) * t
    have hu_ac : ODE.IsAbsolutelyContinuousOn u t₀ T :=
      ODE.isAbsolutelyContinuousOn_add hsqrt_ac hlin_ac
    have hu_nonpos : ∀ᵐ t ∂volume.restrict (Set.Icc t₀ T), deriv u t ≤ 0 := by
      have hae_V := (hV_ac t₀ T le_rfl hT_ge).ae_hasDerivAt_deriv hT_ge
      have hae_ineq :=
        ae_restrict_of_ae_restrict_of_subset (fun _ (ht : _ ∈ Set.Icc t₀ T) ↦ ht.1) hineq
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_V, hae_ineq] with
        t htmem hdV hineq_t
      have hVt_pos : 0 < V t := lt_of_lt_of_le hVT_pos (hpos_on t htmem)
      have hsq : HasDerivAt (fun r ↦ Real.sqrt (V r))
          ((1 / (2 * Real.sqrt (V t))) * deriv V t) t :=
        (hdV.sqrt hVt_pos.ne').congr_deriv (by ring)
      have hlin : HasDerivAt (fun r : ℝ ↦ (c / 2) * r) (c / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (c / 2)
      have hu_t : HasDerivAt u (1 / (2 * Real.sqrt (V t)) * deriv V t + c / 2) t :=
        hsq.add hlin
      rw [hu_t.deriv]
      have hsp : 0 < Real.sqrt (V t) := Real.sqrt_pos.mpr hVt_pos
      have hmul : (1 / (2 * Real.sqrt (V t))) * deriv V t ≤
          (1 / (2 * Real.sqrt (V t))) * (-c * Real.sqrt (V t)) :=
        mul_le_mul_of_nonneg_left hineq_t (by positivity)
      have hcancel : (1 / (2 * Real.sqrt (V t))) * (-c * Real.sqrt (V t)) = -(c / 2) := by
        field_simp [hsp.ne']
      linarith
    have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hT_ge hu_ac hu_nonpos
    dsimp only [u] at hle
    have hcancel : (c / 2) * T = (c / 2) * t₀ + Real.sqrt (V t₀) := by
      dsimp only [T]
      field_simp [hc.ne']
    exact not_lt.mpr (by linarith : Real.sqrt (V T) ≤ 0) hsqrt_VT_pos
  intro t ht
  exact le_antisymm (hVT_zero ▸ hantitone hT_ge (hT_ge.trans ht) ht) (hnonneg t (hT_ge.trans ht))

/-- **Theorem 1** (`\label{teo:mododeslizante}`, lines 483–546):
When the sliding mode control law (`eqn:leidecontrole`) is applied in the Filippov sense
(`v t ∈ ODE.euclideanSetValuedSgn (s t)`) along a locally absolutely continuous trajectory
(`ODE.IsAbsolutelyContinuousOn x₁ a b`) on the STA observer sliding manifold (`x̃₁(t) = 0`,
`x̃̇₁(t) = 0` a.e.), under standing assumptions `(A.1)`–`(A.6)` and the repaired switching gain
condition (`eqn:expressao_rho`, Eq. (35))
`ρ(t) ≥ φ δ̄ (1 + r̄) ‖S₂‖ ‖exp(τ(t) A₂₂) D₂‖ ‖x(t)‖ + η` (`η > 0`, `φ > 1`),
the sliding surface `s(t) = x₁(t) + S₂ x̂₂(t) = 0` is reached and maintained in finite time. -/
theorem sliding_mode_finite_time_reaching {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {B₁ : Matrix n₁ n₁ ℝ} (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ)
    (S₂ : Matrix n₁ n₂ ℝ) (k₁ k₂ : ℝ) {τ : ℝ → ℝ} {rBar : ℝ}
    {d : ℝ → EuclideanSpace ℝ n₁}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h}
    {x₁ xHat₁ xiHat v : ℝ → EuclideanSpace ℝ n₁}
    {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {ρ : ℝ → ℝ}
    {t₀ deltaBar φ η : ℝ}
    (hB₁ : IsUnit B₁)
    (hτ : IsAdmissibleDelay τ rBar)
    (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hφ : 1 < φ) (hη : 0 < η)
    (hx₁_cont : Continuous x₁)
    (hx₁_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn x₁ a b)
    (hv_filippov : ∀ t ≥ t₀,
      v t ∈ ODE.euclideanSetValuedSgn
        (slidingVar S₂ (x₁ t) (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t)))
    (hx₁_deriv : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      HasDerivAt x₁
        (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) +
          mulVecE B₁ (disturbanceRejectionControl B₁ (xiHat t) +
            nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (x₁ t)
              (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) -
            ρ t • mulVecE (slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹ (v t) + d t) +
          mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t)
    (hx₂_del_deriv : ∀ t ≥ t₀,
      HasDerivAt x₂
        (mulVecE A₂₁ (x₁ (t - τ t)) + mulVecE A₂₂ (x₂ (t - τ t)) +
          mulVecE D₂ (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)))
        (t - τ t))
    (hsta_pos : ∀ t ≥ t₀, x₁ t - xHat₁ t = 0)
    (hsta_vel : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      mulVecE A₁₁ (x₁ t - xHat₁ t) +
        mulVecE A₁₂ (predErrorX2 x₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r))) t) +
        mulVecE B₁ (d t) + mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t) -
        staCorrection k₁ k₂ (x₁ t - xHat₁ t) (xiHat t) = 0)
    (hdelay : ∀ t ≥ t₀,
      ‖packState (x₁ (t - τ t)) (x₂ (t - τ t))‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖)
    (hrho : ∀ t ≥ t₀,
      φ * deltaBar * (1 + rBar) * ‖S₂‖ *
        ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖packState (x₁ t) (x₂ t)‖ + η ≤ ρ t) :
    ∃ T ≥ t₀, ∀ t ≥ T,
      slidingVar S₂ (x₁ t) (predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) = 0 := by
  let xHat₂ : ℝ → EuclideanSpace ℝ n₂ :=
    predictorX2 A₂₁ A₂₂ τ x₁ (fun r ↦ x₂ (r - τ r))
  let s : ℝ → EuclideanSpace ℝ n₁ := fun t ↦ slidingVar S₂ (x₁ t) (xHat₂ t)
  let x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂) := fun t ↦ packState (x₁ t) (x₂ t)
  have hxHat₂_deriv : ∀ t ≥ t₀,
      HasDerivAt xHat₂
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) + zetaTwo A₂₂ D₂ τ δ x t) t :=
    fun t ht ↦ hasDerivAt_predictorX2_eq_zetaTwo A₂₁ A₂₂ D₂
      (hτ.2.2.2.1.differentiableAt) hx₁_cont (hx₂_del_deriv t ht)
  have hxHat₂_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn xHat₂ a b := by
    intro a b ha hab
    have hxHat₂_cont : ContinuousOn xHat₂ (Set.Icc a b) :=
      fun t ht ↦ (hxHat₂_deriv t (ha.trans ht.1)).continuousAt.continuousWithinAt
    have hdel_cont : Continuous (fun r : ℝ ↦ r - τ r) :=
      continuous_id.sub hτ.2.2.2.1.continuous
    have hx₂_del_cont : ContinuousOn (fun r ↦ x₂ (r - τ r)) (Set.Icc a b) :=
      fun t ht ↦ ContinuousAt.comp (g := x₂) (f := fun r ↦ r - τ r)
        (hx₂_del_deriv t (ha.trans ht.1)).continuousAt hdel_cont.continuousAt |>.continuousWithinAt
    have hx₁_del_cont : ContinuousOn (fun r ↦ x₁ (r - τ r)) (Set.Icc a b) :=
      (hx₁_cont.comp hdel_cont).continuousOn
    have hexp_cont : Continuous (fun r : ℝ ↦ NormedSpace.exp (τ r • A₂₂) * D₂) :=
      (continuous_iff_continuousAt.mpr fun r ↦
        ((hasDerivAt_exp_smul_const A₂₂ (τ r)).scomp r
          hτ.2.2.2.1.differentiableAt.hasDerivAt).continuousAt).matrix_mul continuous_const
    let g : ℝ → ℝ := fun t ↦
      ‖A₂₁‖ * ‖x₁ t‖ + ‖A₂₂‖ * ‖xHat₂ t‖ +
        deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ *
          (‖x₁ (t - τ t)‖ + ‖x₂ (t - τ t)‖)
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      ((continuousOn_const.mul hx₁_cont.norm.continuousOn).add
        (continuousOn_const.mul hxHat₂_cont.norm)).add
        ((continuousOn_const.mul hexp_cont.norm.continuousOn).mul
          (hx₁_del_cont.norm.add hx₂_del_cont.norm))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hxHat₂_lip : LipschitzOnWith M.toNNReal xHat₂ (Set.Icc a b) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
        (fun t ht ↦ (hxHat₂_deriv t (ha.trans ht.1)).hasDerivWithinAt) fun t ht ↦ ?_
      have hx_del_norm : ‖x (t - τ t)‖ ≤ ‖x₁ (t - τ t)‖ + ‖x₂ (t - τ t)‖ := by
        have hsq := norm_sq_packState (x₁ (t - τ t)) (x₂ (t - τ t))
        nlinarith [norm_nonneg (x (t - τ t)), norm_nonneg (x₁ (t - τ t)),
          norm_nonneg (x₂ (t - τ t))]
      have hzeta_le : ‖zetaTwo A₂₂ D₂ τ δ x t‖ ≤
          deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ *
            (‖x₁ (t - τ t)‖ + ‖x₂ (t - τ t)‖) := by
        have : 0 < deltaBar := hδ.1
        have : 0 < rBar := hτ.1
        exact (norm_zetaTwo_le A₂₂ D₂ hτ hδ x t).trans
          (mul_le_mul_of_nonneg_left hx_del_norm (by positivity))
      have htri : ‖mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) + zetaTwo A₂₂ D₂ τ δ x t‖ ≤
          g t :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mulVecE_le A₂₁ _) (norm_mulVecE_le A₂₂ _)))
          hzeta_le)
      rw [← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal M ((norm_nonneg (g t)).trans (hM t ht))]
      exact htri.trans ((le_abs_self (g t)).trans (hM t ht))
    obtain ⟨v', hv', hrep', _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hxHat₂_lip
    exact ⟨v', hv', hrep'⟩
  have hs_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn s a b := by
    intro a b ha hab
    have hS₂_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ mulVecE S₂ (xHat₂ t)) a b :=
      ODE.isAbsolutelyContinuousOn_comp_lipschitz (f := mulVecECLM S₂) hab
        (mulVecECLM S₂).lipschitzWith.lipschitzOnWith (mapsTo_univ xHat₂ (Set.Icc a b))
        (hxHat₂_ac a b ha hab)
    simpa only [s, slidingVar_def, mulVecECLM_apply] using
      ODE.isAbsolutelyContinuousOn_add (hx₁_ac a b ha hab) hS₂_ac
  let V : ℝ → ℝ := fun t ↦ slidingLyapunov (s t)
  have hV_eq : V = fun t ↦ (1 / 2 : ℝ) * ‖s t‖ ^ 2 := by
    ext t
    dsimp only [V]
    rw [slidingLyapunov_eq_norm_sq_div_two]
    ring
  have hV_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn V a b := by
    intro a b ha hab
    rw [hV_eq]
    exact ODE.isAbsolutelyContinuousOn_half_norm_sq hab (hs_ac a b ha hab)
  have hc : 0 < η * Real.sqrt 2 := by positivity
  have hV_ineq : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv V t ≤ -(η * Real.sqrt 2) * Real.sqrt (V t) := by
    refine ae_restrict_Ici_of_forall_Icc fun b hb ↦ ?_
    have hs_b := hs_ac t₀ b le_rfl hb
    have hae_s := hs_b.ae_hasDerivAt_deriv hb
    have hae_V := ODE.ae_hasDerivAt_half_norm_sq hb hs_b
    have hx₁_b :=
      ae_restrict_of_ae_restrict_of_subset (fun _ (ht : _ ∈ Set.Icc t₀ b) ↦ ht.1) hx₁_deriv
    have hsta_b :=
      ae_restrict_of_ae_restrict_of_subset (fun _ (ht : _ ∈ Set.Icc t₀ b) ↦ ht.1) hsta_vel
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_s, hae_V, hx₁_b, hsta_b] with
      t htmem hds hdV hx₁_t hsta_vel_t
    have ht : t₀ ≤ t := htmem.1
    have hxi_t : xiHat t = mulVecE B₁ (d t) + zetaOne D₁ δ (x t) t +
        mulVecE A₁₂ (x₂ t - xHat₂ t) := by
      have h := hatXi_eq_on_sta_sliding A₁₁ A₁₂ B₁ D₁ k₁ k₂ (hsta_pos t ht) hsta_vel_t
      rwa [← zetaOne_def D₁ δ (x t) t, predErrorX2_apply] at h
    have hs_t : HasDerivAt s (mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ t • v t) t := by
      have hS₂_xHat₂ : HasDerivAt (fun r ↦ mulVecE S₂ (xHat₂ r))
          (mulVecE S₂ (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) +
            zetaTwo A₂₂ D₂ τ δ x t)) t :=
        hasDerivAt_mulVecE S₂ (hxHat₂_deriv t ht)
      refine (hx₁_t.add hS₂_xHat₂).congr_deriv ?_
      have hcl := closedLoop_s_rhs_eq A₁₁ A₁₂ A₂₁ A₂₂ S₂ (ρ t) hB₁ hxi_t
        (x₁ := x₁ t) (xHat₂ := xHat₂ t) (ζ₂ := zetaTwo A₂₂ D₂ τ δ x t)
      have hSB_inv : B₁ * (slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹ = 1 := by
        rw [slidingMatrix_mul_fullB]
        exact Matrix.mul_nonsing_inv B₁ ((Matrix.isUnit_iff_isUnit_det B₁).mp hB₁)
      have hsw :
          mulVecE B₁ (disturbanceRejectionControl B₁ (xiHat t) +
            nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (x₁ t) (xHat₂ t) -
            ρ t • mulVecE (slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹ (v t) + d t) =
          mulVecE B₁ (smcControlLaw A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (ρ t) (xiHat t) (x₁ t) (xHat₂ t)) +
            mulVecE B₁ (d t) + ρ t • vecSign (s t) - ρ t • v t := by
        simp only [smcControlLaw_def, switchingControl_def,
          mulVecE_add, mulVecE_sub, mulVecE_smul, mulVecE_mulVecE, hSB_inv, one_mulVecE, s]
        module
      rw [hsw, ← zetaOne_def D₁ δ (x t) t]
      calc _ = ((mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) +
              mulVecE B₁ (smcControlLaw A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (ρ t) (xiHat t) (x₁ t) (xHat₂ t)) +
              mulVecE B₁ (d t) + zetaOne D₁ δ (x t) t) +
            mulVecE S₂ (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) + zetaTwo A₂₂ D₂ τ δ x t)) +
          (ρ t • vecSign (s t) - ρ t • v t) := by module
        _ = mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ t • v t := by rw [hcl]; module
    have hnonneg : 0 ≤ φ * deltaBar * (1 + rBar) * ‖S₂‖ *
        ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖ := by
      have : 0 < deltaBar := hδ.1
      have : 0 < rBar := hτ.1
      positivity
    have hρ : 0 ≤ ρ t := by linarith [hrho t ht]
    have h1 := lyapunov_sliding_deriv_le_of_filippov A₂₂ D₂ S₂ hτ hδ hρ
      (hv_filippov t ht) x t (hdelay t ht)
    have hmul : ‖s t‖ * η ≤
        ‖s t‖ * (ρ t - φ * deltaBar * (1 + rBar) * ‖S₂‖ *
          ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖) :=
      mul_le_mul_of_nonneg_left (by linarith [hrho t ht]) (norm_nonneg (s t))
    have h2 : ⟪s t, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ t • v t⟫ ≤ -η * ‖s t‖ := by
      linarith
    rw [norm_eq_sqrt_two_mul_slidingLyapunov, Real.sqrt_mul (by norm_num)] at h2
    have hV_deriv_eq : deriv V t =
        ⟪s t, mulVecE S₂ (zetaTwo A₂₂ D₂ τ δ x t) - ρ t • v t⟫ := by
      rw [hV_eq, hdV.deriv, ← hds.deriv, hs_t.deriv]
    rw [hV_deriv_eq]
    dsimp only [V]
    linarith
  have hzero := finite_time_zero_of_ac_ae_deriv_le_neg_sqrt hc hV_ac
    (fun t _ ↦ slidingLyapunov_nonneg (s t)) hV_ineq
  refine ⟨t₀ + 2 * Real.sqrt (V t₀) / (η * Real.sqrt 2), ?_, ?_⟩
  · have : 0 ≤ Real.sqrt (V t₀) := Real.sqrt_nonneg _
    have : 0 ≤ 2 * Real.sqrt (V t₀) / (η * Real.sqrt 2) := by positivity
    linarith
  · intro t ht
    exact (slidingLyapunov_eq_zero_iff (s t)).mp (hzero t ht)

end FiniteTimeReaching

/-! ### Section 4.2.3: Quadratic Lyapunov Function, Spectral Bounds, and Lyapunov Existence -/

section QuadraticLyapunov

/-- Quadratic Lyapunov function `V₂(x̂₂) = ⟪x̂₂, P₂ x̂₂⟫ = x̂₂ᵀ P₂ x̂₂` (line 580). -/
noncomputable def lyapunovQuad {n₂ : Type*} [Fintype n₂] (P₂ : Matrix n₂ n₂ ℝ)
    (xHat₂ : EuclideanSpace ℝ n₂) : ℝ :=
  ⟪xHat₂, mulVecE P₂ xHat₂⟫

theorem lyapunovQuad_def {n₂ : Type*} [Fintype n₂] (P₂ : Matrix n₂ n₂ ℝ)
    (xHat₂ : EuclideanSpace ℝ n₂) :
    lyapunovQuad P₂ xHat₂ = ⟪xHat₂, mulVecE P₂ xHat₂⟫ := rfl

@[simp]
lemma lyapunovQuad_zero {n₂ : Type*} [Fintype n₂] (P₂ : Matrix n₂ n₂ ℝ) :
    lyapunovQuad P₂ 0 = 0 := by
  simp [lyapunovQuad]

/-- Lower Rayleigh bound `λ_min(P₂) ‖x‖² ≤ xᵀ P₂ x` via canonical
`Matrix.IsHermitian.minEigenvalue`. -/
theorem lambdaMin_mul_norm_sq_le_lyapunovQuad {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Nonempty n₂] {P₂ : Matrix n₂ n₂ ℝ} (hP₂ : P₂.IsHermitian) (x : EuclideanSpace ℝ n₂) :
    hP₂.minEigenvalue * ‖x‖ ^ 2 ≤ lyapunovQuad P₂ x := by
  simpa only [lyapunovQuad_def, mulVecE_eq_toEuclideanLin, RCLike.re_to_real] using
    hP₂.minEigenvalue_mul_norm_sq_le_re_inner x

/-- Upper Rayleigh bound `xᵀ P₂ x ≤ λ_max(P₂) ‖x‖²` (line 583) via canonical
`Matrix.IsHermitian.maxEigenvalue`. -/
theorem lyapunovQuad_le_lambdaMax_mul_norm_sq {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Nonempty n₂] {P₂ : Matrix n₂ n₂ ℝ} (hP₂ : P₂.IsHermitian) (x : EuclideanSpace ℝ n₂) :
    lyapunovQuad P₂ x ≤ hP₂.maxEigenvalue * ‖x‖ ^ 2 := by
  simpa only [lyapunovQuad_def, mulVecE_eq_toEuclideanLin, RCLike.re_to_real] using
    hP₂.re_inner_le_maxEigenvalue_mul_norm_sq x

/-- Operator-norm bound `‖P₂ x‖ ≤ λ_max(P₂) ‖x‖` for a positive-definite matrix `P₂`
(used in `2 ⟪x̂₂, P₂ ζ₂⟫ ≤ 2 λ_max(P₂) ‖x̂₂‖ ‖ζ₂‖` on line 583). -/
theorem norm_mulVecE_le_lambdaMax_mul_norm {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Nonempty n₂] {P₂ : Matrix n₂ n₂ ℝ} (hP₂ : P₂.PosDef) (x : EuclideanSpace ℝ n₂) :
    ‖mulVecE P₂ x‖ ≤ hP₂.isHermitian.maxEigenvalue * ‖x‖ := by
  rw [← hP₂.posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact norm_mulVecE_le P₂ x

/-- Time derivative of `V₂(x̂₂(t)) = x̂₂(t)ᵀ P₂ x̂₂(t)` along `x̂̇₂ = Ā₂₂ x̂₂ + ζ₂` when
`P₂` is symmetric (`P₂ᵀ = P₂`) and solves the continuous-time Lyapunov equation
`P₂ Ā₂₂ + Ā₂₂ᵀ P₂ = -I` (Eq. (45), line 582):
`V̇₂(x̂₂) = -‖x̂₂‖² + 2 ⟪x̂₂, P₂ ζ₂⟫`. -/
theorem hasDerivAt_lyapunovQuad_of_lyapunovEq {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (P₂ ABar₂₂ : Matrix n₂ n₂ ℝ) {xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {ζ₂ : EuclideanSpace ℝ n₂} {t : ℝ}
    (hP₂ : P₂.IsSymm) (hlyap : P₂ * ABar₂₂ + ABar₂₂ᵀ * P₂ = -1)
    (hxHat₂ : HasDerivAt xHat₂ (mulVecE ABar₂₂ (xHat₂ t) + ζ₂) t) :
    HasDerivAt (fun r ↦ lyapunovQuad P₂ (xHat₂ r))
      (-‖xHat₂ t‖ ^ 2 + 2 * ⟪xHat₂ t, mulVecE P₂ ζ₂⟫) t := by
  have hP₂_x : HasDerivAt (fun r ↦ mulVecE P₂ (xHat₂ r))
      (mulVecE P₂ (mulVecE ABar₂₂ (xHat₂ t) + ζ₂)) t :=
    hasDerivAt_mulVecE P₂ hxHat₂
  refine (hxHat₂.inner ℝ hP₂_x).congr_deriv ?_
  have h1 : ⟪mulVecE ABar₂₂ (xHat₂ t) + ζ₂, mulVecE P₂ (xHat₂ t)⟫ =
      ⟪xHat₂ t, mulVecE (ABar₂₂ᵀ * P₂) (xHat₂ t)⟫ + ⟪xHat₂ t, mulVecE P₂ ζ₂⟫ := by
    rw [inner_add_left, inner_mulVecE_left ABar₂₂, mulVecE_mulVecE]
    congr 1
    rw [real_inner_comm, inner_mulVecE_left P₂, hP₂.eq]
  have h2 : ⟪xHat₂ t, mulVecE P₂ (mulVecE ABar₂₂ (xHat₂ t) + ζ₂)⟫ =
      ⟪xHat₂ t, mulVecE (P₂ * ABar₂₂) (xHat₂ t)⟫ + ⟪xHat₂ t, mulVecE P₂ ζ₂⟫ := by
    rw [mulVecE_add, inner_add_right, mulVecE_mulVecE]
  have hsum : ⟪xHat₂ t, mulVecE (P₂ * ABar₂₂) (xHat₂ t)⟫ +
      ⟪xHat₂ t, mulVecE (ABar₂₂ᵀ * P₂) (xHat₂ t)⟫ = -‖xHat₂ t‖ ^ 2 := by
    have hneg1 : mulVecE (-1 : Matrix n₂ n₂ ℝ) (xHat₂ t) = -xHat₂ t := by
      ext i
      simp [mulVecE_def, Matrix.neg_mulVec]
    rw [← inner_add_right, ← add_mulVecE, hlyap, hneg1,
      inner_neg_right, real_inner_self_eq_norm_sq]
  linarith

/-- Continuous-time Lyapunov certificate existence (`main.tex` line 580): for any Hurwitz-stable
real matrix `A`, there exists a positive-definite matrix `P₂` solving `P₂ * A + Aᵀ * P₂ = -1`. -/
theorem exists_posDef_lyapunov_of_isHurwitzStable {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {A : Matrix n₂ n₂ ℝ} (hA : A.IsHurwitzStable) :
    ∃ P₂ : Matrix n₂ n₂ ℝ, P₂.PosDef ∧ P₂ * A + Aᵀ * P₂ = -1 := by
  let Φ : Matrix.symMatrixSubmodule n₂ ℝ →ₗ[ℝ] Matrix.symMatrixSubmodule n₂ ℝ := 0
  have hΦ : Matrix.IsPositiveSymOp Φ := fun _ _ ↦ by simpa [Φ] using Matrix.PosSemidef.zero
  have htfae := Matrix.tfae_positiveLyapunov_sym Aᵀ Φ hΦ
  have hAT : Aᵀ.IsHurwitzStable := (Matrix.isHurwitzStable_transpose_iff A).mpr hA
  have h5 : Matrix.IsHurwitzOp (Matrix.lyapunovSymCLM Aᵀ) ∧
      spectralRadius ℂ ((Ring.inverse (Matrix.lyapunovSymCLM Aᵀ)).comp
        Φ.toContinuousLinearMap).complexify < 1 := by
    refine ⟨(Matrix.isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable Aᵀ).mpr hAT, ?_⟩
    have h0 : ((Ring.inverse (Matrix.lyapunovSymCLM Aᵀ)).comp
        Φ.toContinuousLinearMap).complexify = 0 := by
      ext z i j <;> simp [Φ]
    rw [h0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  have h1 := (htfae.out 5 1).mp h5
  obtain ⟨P₂, hP₂_pos, hP₂_eq⟩ := h1 ⟨1, Matrix.isSymm_one⟩ Matrix.PosDef.one
  refine ⟨P₂.1, hP₂_pos, ?_⟩
  have hcoe := congrArg Subtype.val hP₂_eq
  simp only [Matrix.coe_lyapunovSymMap_apply, Φ, LinearMap.zero_apply,
    add_zero, Matrix.transpose_transpose, Submodule.coe_neg] at hcoe
  rwa [add_comm] at hcoe

/-- Combined pole-placement and Lyapunov-certificate existence (`main.tex` lines 405 & 580):
if the partitioned plant `(fullA A₁₁ A₁₂ A₂₁ A₂₂, fullB B₁)` is controllable, then there exist
a sliding-surface gain `S₂ : Matrix n₁ n₂ ℝ` and a positive-definite matrix
`P₂ : Matrix n₂ n₂ ℝ` such that `Ā₂₂ = aBar22 A₂₂ A₂₁ S₂` is Hurwitz stable and solves
`P₂ * Ā₂₂ + Ā₂₂ᵀ * P₂ = -1`. -/
theorem exists_lyapunov_of_isControllable_full
    {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₁ m ℝ)
    (hctrl : Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := n₂) B₁)) :
    ∃ (S₂ : Matrix n₁ n₂ ℝ) (P₂ : Matrix n₂ n₂ ℝ),
      (aBar22 A₂₂ A₂₁ S₂).IsHurwitzStable ∧
      P₂.PosDef ∧
      P₂ * aBar22 A₂₂ A₂₁ S₂ + (aBar22 A₂₂ A₂₁ S₂)ᵀ * P₂ = -1 := by
  obtain ⟨S₂, hS₂⟩ :=
    exists_slidingMatrix_isHurwitzStable_of_isControllable_full A₁₁ A₁₂ A₂₁ A₂₂ B₁ hctrl
  obtain ⟨P₂, hP₂, hlyap⟩ := exists_posDef_lyapunov_of_isHurwitzStable hS₂
  exact ⟨S₂, P₂, hS₂, hP₂, hlyap⟩

end QuadraticLyapunov

/-! ### Section 4.2.4: Corollary 1 — Asymptotic Stability and Affine Ultimate Boundedness -/

section AsymptoticStability

/-- Shared prediction-error, state-norm, and `zetaTwo` bounds on the sliding manifold
`s = 0` under affine parametric uncertainty `‖δ(x, t)‖ ≤ δ̄₁ ‖x‖ + δ̄₂`. -/
private lemma sliding_affine_bounds {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar τMax : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h}
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {t₀ deltaBar₁ deltaBar₂ φ M : ℝ}
    (hτ : IsAdmissibleDelay τ rBar)
    (hτ_max : ∀ t ≥ t₀, τ t ≤ τMax)
    (hδ₁ : 0 ≤ deltaBar₁) (hδ₂ : 0 ≤ deltaBar₂)
    (hδ : ∀ (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ),
      ‖δ x t‖ ≤ deltaBar₁ * ‖x‖ + deltaBar₂)
    (hφ : 0 ≤ φ) (hM : 0 < M)
    (hkernel : ∀ s ∈ Set.Icc (0 : ℝ) τMax, ‖NormedSpace.exp (s • A₂₂) * D₂‖ ≤ M)
    (hq : τMax * deltaBar₁ * M * φ < 1)
    (hslide : ∀ t ≥ t₀, slidingVar S₂ (x₁ t) (xHat₂ t) = 0)
    (hpred_err : ∀ t ≥ t₀,
      predErrorX2 x₂ xHat₂ t =
        ∫ θ in (t - τ t)..t,
          mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ))
    (hint_norm : ∀ t ≥ t₀,
      IntervalIntegrable
        (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
          (δ (packState (x₁ θ) (x₂ θ)) θ)‖)
        volume (t - τ t) t)
    (hdelay_interval : ∀ t ≥ t₀, ∀ θ ∈ Set.Icc (t - τ t) t,
      ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) :
    ∀ t ≥ t₀,
      ‖predErrorX2 x₂ xHat₂ t‖ ≤
        (τMax * deltaBar₁ * M * φ) * ‖packState (x₁ t) (x₂ t)‖ + τMax * deltaBar₂ * M ∧
      ‖packState (x₁ t) (x₂ t)‖ ≤
        (Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - τMax * deltaBar₁ * M * φ)) * ‖xHat₂ t‖ +
          (τMax * deltaBar₂ * M) / (1 - τMax * deltaBar₁ * M * φ) ∧
      ‖zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t‖ ≤
        ((1 + rBar) * M * deltaBar₁ * φ * Real.sqrt (1 + ‖S₂‖ ^ 2) /
          (1 - τMax * deltaBar₁ * M * φ)) * ‖xHat₂ t‖ +
          (1 + rBar) * M * deltaBar₂ / (1 - τMax * deltaBar₁ * M * φ) := by
  intro t ht
  let q₁ : ℝ := τMax * deltaBar₁ * M * φ
  let e₂ : ℝ := τMax * deltaBar₂ * M
  have h1mq_pos : 0 < 1 - q₁ := sub_pos.mpr hq
  have hrBar_pos : 0 < rBar := hτ.1
  have hτMax_nn : 0 ≤ τMax := (hτ.2.2.1 t₀).trans (hτ_max t₀ le_rfl)
  have hd_nn : 0 ≤ τ t := hτ.2.2.1 t
  have hab : t - τ t ≤ t := by linarith
  have herr_norm : ‖predErrorX2 x₂ xHat₂ t‖ ≤ q₁ * ‖packState (x₁ t) (x₂ t)‖ + e₂ := by
    rw [hpred_err t ht]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
        (δ (packState (x₁ θ) (x₂ θ)) θ)) hab
    have h2 : (∫ θ in (t - τ t)..t,
        ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
          (δ (packState (x₁ θ) (x₂ θ)) θ)‖) ≤
        ∫ _θ in (t - τ t)..t,
          M * (deltaBar₁ * (φ * ‖packState (x₁ t) (x₂ t)‖) + deltaBar₂) ∂volume := by
      refine intervalIntegral.integral_mono_on hab (hint_norm t ht)
        intervalIntegrable_const fun θ hθ ↦ ?_
      have hs : t - θ ∈ Set.Icc (0 : ℝ) τMax :=
        ⟨by linarith [hθ.2], by linarith [hθ.1, hτ_max t ht]⟩
      exact (norm_mulVecE_le _ _).trans ((mul_le_mul (hkernel _ hs) (hδ _ θ)
        (norm_nonneg _) hM.le).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hdelay_interval t ht θ hθ) hδ₁) le_rfl) hM.le))
    have h3 : (∫ _θ in (t - τ t)..t,
          M * (deltaBar₁ * (φ * ‖packState (x₁ t) (x₂ t)‖) + deltaBar₂) ∂volume) =
        τ t * (M * (deltaBar₁ * (φ * ‖packState (x₁ t) (x₂ t)‖) + deltaBar₂)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]
    have hc_nn : 0 ≤ M * (deltaBar₁ * (φ * ‖packState (x₁ t) (x₂ t)‖) + deltaBar₂) := by
      have : 0 ≤ ‖packState (x₁ t) (x₂ t)‖ := norm_nonneg _; positivity
    have h4 : τ t * (M * (deltaBar₁ * (φ * ‖packState (x₁ t) (x₂ t)‖) + deltaBar₂)) ≤
        q₁ * ‖packState (x₁ t) (x₂ t)‖ + e₂ :=
      (mul_le_mul_of_nonneg_right (hτ_max t ht) hc_nn).trans_eq (by dsimp only [q₁, e₂]; ring)
    linarith
  have hslide_x₁ : x₁ t = -mulVecE S₂ (xHat₂ t) := by
    have hs0 := hslide t ht; rw [slidingVar_def] at hs0; exact eq_neg_of_add_eq_zero_left hs0
  have hsplit : packState (x₁ t) (x₂ t) =
      packState (x₁ t) (xHat₂ t) + packState 0 (predErrorX2 x₂ xHat₂ t) := by
    rw [← packState_add, add_zero, predErrorX2_apply]; congr 1; abel
  have herr_pack : ‖packState (0 : EuclideanSpace ℝ n₁) (predErrorX2 x₂ xHat₂ t)‖ =
      ‖predErrorX2 x₂ xHat₂ t‖ := by
    have hsq : ‖packState (0 : EuclideanSpace ℝ n₁) (predErrorX2 x₂ xHat₂ t)‖ ^ 2 =
        ‖predErrorX2 x₂ xHat₂ t‖ ^ 2 := by
      rw [norm_sq_packState, norm_zero, sq, zero_mul, zero_add]
    nlinarith [norm_nonneg (packState (0 : EuclideanSpace ℝ n₁) (predErrorX2 x₂ xHat₂ t)),
      norm_nonneg (predErrorX2 x₂ xHat₂ t)]
  have hx_bound : ‖packState (x₁ t) (x₂ t)‖ ≤
      (Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - q₁)) * ‖xHat₂ t‖ + e₂ / (1 - q₁) := by
    have h1 := norm_packState_le_sqrt_one_add S₂ (x₁ t) (xHat₂ t) hslide_x₁
    have htri : ‖packState (x₁ t) (x₂ t)‖ ≤
        Real.sqrt (1 + ‖S₂‖ ^ 2) * ‖xHat₂ t‖ + (q₁ * ‖packState (x₁ t) (x₂ t)‖ + e₂) := by
      calc ‖packState (x₁ t) (x₂ t)‖
          = ‖packState (x₁ t) (xHat₂ t) + packState 0 (predErrorX2 x₂ xHat₂ t)‖ := by rw [hsplit]
        _ ≤ ‖packState (x₁ t) (xHat₂ t)‖ +
              ‖packState (0 : EuclideanSpace ℝ n₁) (predErrorX2 x₂ xHat₂ t)‖ := norm_add_le _ _
        _ = ‖packState (x₁ t) (xHat₂ t)‖ + ‖predErrorX2 x₂ xHat₂ t‖ := by rw [herr_pack]
        _ ≤ Real.sqrt (1 + ‖S₂‖ ^ 2) * ‖xHat₂ t‖ +
              (q₁ * ‖packState (x₁ t) (x₂ t)‖ + e₂) := by linarith
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1mq_pos]
    linarith
  have hzeta :
      ‖zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t‖ ≤
        ((1 + rBar) * M * deltaBar₁ * φ * Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - q₁)) * ‖xHat₂ t‖ +
          (1 + rBar) * M * deltaBar₂ / (1 - q₁) := by
    have hdelay_t := hdelay_interval t ht (t - τ t) ⟨le_rfl, by linarith [hτ.2.2.1 t]⟩
    have hker_pt := hkernel (τ t) ⟨hτ.2.2.1 t, hτ_max t ht⟩
    have hrate : ‖1 - deriv τ t‖ ≤ 1 + rBar :=
      (norm_sub_le (1 : ℝ) (deriv τ t)).trans (by rw [norm_one]; linarith [hτ.2.2.2.2 t])
    have h1 : ‖zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t‖ ≤
        (1 + rBar) * M * (deltaBar₁ * φ * ‖packState (x₁ t) (x₂ t)‖ + deltaBar₂) := by
      rw [zetaTwo_def, norm_smul]
      refine (mul_le_mul hrate ((norm_mulVecE_le _ _).trans
        (mul_le_mul hker_pt (hδ _ _) (norm_nonneg _) hM.le)) (norm_nonneg _)
        (by positivity)).trans ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hdelay_t hδ₁) le_rfl) hM.le)
        (by positivity)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hx_bound (mul_nonneg hδ₁ hφ)) (le_refl deltaBar₂))
      (by positivity : 0 ≤ (1 + rBar) * M)
    have hcancel :
        (1 + rBar) * M * (deltaBar₁ * φ *
          ((Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - q₁)) * ‖xHat₂ t‖ + e₂ / (1 - q₁)) + deltaBar₂) =
        ((1 + rBar) * M * deltaBar₁ * φ * Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - q₁)) * ‖xHat₂ t‖ +
          (1 + rBar) * M * deltaBar₂ / (1 - q₁) := by
      field_simp [h1mq_pos.ne']; dsimp only [q₁, e₂]; ring
    exact h1.trans (h2.trans_eq hcancel)
  exact ⟨herr_norm, hx_bound, hzeta⟩

private lemma two_inner_mulVecE_le {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {P₂ : Matrix n₂ n₂ ℝ} (hP₂ : P₂.PosDef) (x ζ : EuclideanSpace ℝ n₂) :
    2 * ⟪x, mulVecE P₂ ζ⟫ ≤ 2 * hP₂.isHermitian.maxEigenvalue * ‖x‖ * ‖ζ‖ := by
  have h1 := (real_inner_le_norm x (mulVecE P₂ ζ)).trans
    (mul_le_mul_of_nonneg_left (norm_mulVecE_le_lambdaMax_mul_norm hP₂ ζ) (norm_nonneg x))
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

private lemma two_inner_mulVecE_le_affine {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {P₂ : Matrix n₂ n₂ ℝ} (hP₂ : P₂.PosDef) (lMax : ℝ)
    (hlMax : lMax = hP₂.isHermitian.maxEigenvalue) (x ζ : EuclideanSpace ℝ n₂) {a b : ℝ}
    (hζ : ‖ζ‖ ≤ a * ‖x‖ + b) :
    2 * ⟪x, mulVecE P₂ ζ⟫ ≤ 2 * lMax * a * ‖x‖ ^ 2 + 2 * lMax * b * ‖x‖ := by
  subst hlMax
  have hlMax_nn : 0 ≤ hP₂.isHermitian.maxEigenvalue :=
    (hP₂.minEigenvalue_pos.trans_le hP₂.isHermitian.minEigenvalue_le_maxEigenvalue).le
  have h1 := two_inner_mulVecE_le hP₂ x ζ
  have h2 := mul_le_mul_of_nonneg_left hζ
    (by positivity : 0 ≤ 2 * hP₂.isHermitian.maxEigenvalue * ‖x‖)
  exact (h1.trans h2).trans_eq (by ring)

private lemma norm_le_sqrt_lyapunovQuad_div {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Nonempty n₂] {P₂ : Matrix n₂ n₂ ℝ} (hP₂ : P₂.PosDef) (x : EuclideanSpace ℝ n₂) :
    ‖x‖ ≤ Real.sqrt (lyapunovQuad P₂ x) / Real.sqrt hP₂.isHermitian.minEigenvalue := by
  have hlMin := hP₂.minEigenvalue_pos
  have h1 : Real.sqrt hP₂.isHermitian.minEigenvalue * ‖x‖ ≤ Real.sqrt (lyapunovQuad P₂ x) := by
    calc Real.sqrt hP₂.isHermitian.minEigenvalue * ‖x‖
        = Real.sqrt (hP₂.isHermitian.minEigenvalue * ‖x‖ ^ 2) := by
            rw [Real.sqrt_mul hlMin.le, Real.sqrt_sq (norm_nonneg x)]
      _ ≤ Real.sqrt (lyapunovQuad P₂ x) :=
          Real.sqrt_le_sqrt (lambdaMin_mul_norm_sq_le_lyapunovQuad hP₂.isHermitian x)
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hlMin)).mpr h1

/-- Quadratic Lyapunov derivative bound on the sliding manifold (`s = 0`, so `x₁ = -S₂ x̂₂`)
under the Razumikhin condition `‖x(t - τ(t))‖ ≤ φ ‖x(t)‖` (Eqs. (46)–(47), lines 583–611):
`V̇₂(t) ≤ -λ_max(P₂) ‖x̂₂(t)‖² (1 / λ_max(P₂) - β₁)`, where
`β₁ = 2 φ δ̄ (1 + r̄) √(1 + ‖S₂‖²) ‖exp(τ(t) A₂₂) D₂‖`. -/
theorem lyapunovQuad_sliding_deriv_le {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (S₂ : Matrix n₁ n₂ ℝ) (P₂ : Matrix n₂ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar φ : ℝ}
    (hP₂ : P₂.PosDef) (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hφ : 0 ≤ φ)
    (x₁ : ℝ → EuclideanSpace ℝ n₁) (x₂ : ℝ → EuclideanSpace ℝ n₂)
    (xHat₂ : ℝ → EuclideanSpace ℝ n₂) (t : ℝ)
    (hslide : x₁ t = -mulVecE S₂ (xHat₂ t))
    (hdelay : ‖packState (x₁ (t - τ t)) (x₂ (t - τ t))‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖)
    (hx₂_eq : x₂ t = xHat₂ t) :
    -‖xHat₂ t‖ ^ 2 + 2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ
      (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫ ≤
      -(hP₂.isHermitian.maxEigenvalue) * ‖xHat₂ t‖ ^ 2 *
        (1 / hP₂.isHermitian.maxEigenvalue -
          2 * φ * deltaBar * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) *
            ‖NormedSpace.exp (τ t • A₂₂) * D₂‖) := by
  let lMax : ℝ := hP₂.isHermitian.maxEigenvalue
  let β₁ : ℝ := 2 * φ * deltaBar * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) *
    ‖NormedSpace.exp (τ t • A₂₂) * D₂‖
  have hlMax_pos : 0 < lMax :=
    hP₂.minEigenvalue_pos.trans_le hP₂.isHermitian.minEigenvalue_le_maxEigenvalue
  have hx_bound : ‖packState (x₁ t) (x₂ t)‖ ≤ Real.sqrt (1 + ‖S₂‖ ^ 2) * ‖xHat₂ t‖ := by
    rw [hx₂_eq]
    exact norm_packState_le_sqrt_one_add S₂ (x₁ t) (xHat₂ t) hslide
  have hzeta :
      ‖zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t‖ ≤
        φ * deltaBar * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) *
          ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖xHat₂ t‖ := by
    have : 0 < deltaBar := hδ.1
    have : 0 < rBar := hτ.1
    have hbase := norm_zetaTwo_le_of_delayed_bound A₂₂ D₂ hτ hδ
      (fun r ↦ packState (x₁ r) (x₂ r)) t hdelay
    exact (hbase.trans (mul_le_mul_of_nonneg_left hx_bound (by positivity))).trans_eq (by ring)
  have h2inner :
      2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫ ≤
        lMax * ‖xHat₂ t‖ ^ 2 * β₁ :=
    (two_inner_mulVecE_le_affine hP₂ lMax rfl (xHat₂ t) _
      (hzeta.trans_eq (add_zero _).symm)).trans_eq (by dsimp only [β₁]; ring)
  have hdiag : -lMax * ‖xHat₂ t‖ ^ 2 * (1 / lMax - β₁) =
      -‖xHat₂ t‖ ^ 2 + lMax * ‖xHat₂ t‖ ^ 2 * β₁ := by
    field_simp [hlMax_pos.ne']
    ring
  change -‖xHat₂ t‖ ^ 2 + 2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ
      (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫ ≤
    -lMax * ‖xHat₂ t‖ ^ 2 * (1 / lMax - β₁)
  linarith

/-- Grönwall exponential decay lemma: if `V'(t) ≤ -α V(t)` for all `t ≥ t₀`, then
`V(t) ≤ V(t₀) exp(-α (t - t₀))` for all `t ≥ t₀`. -/
theorem exponential_decay_of_deriv_le_neg_mul {V V' : ℝ → ℝ} {t₀ α : ℝ}
    (hderiv : ∀ t ≥ t₀, HasDerivAt V (V' t) t)
    (hineq : ∀ t ≥ t₀, V' t ≤ -α * V t) :
    ∀ t ≥ t₀, V t ≤ V t₀ * Real.exp (-α * (t - t₀)) := by
  let W : ℝ → ℝ := fun t ↦ V t * Real.exp (α * t)
  have hW_deriv : ∀ t ≥ t₀, HasDerivAt W ((V' t + α * V t) * Real.exp (α * t)) t := fun t ht ↦
    ((hderiv t ht).mul (by simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp)).congr_deriv
      (by ring)
  have hW_anti : AntitoneOn W (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hW_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht₀ : t₀ ≤ t := interior_subset ht
    rw [(hW_deriv t ht₀).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq t ht₀]) (Real.exp_pos _).le
  intro t ht
  have hle : W t ≤ W t₀ := hW_anti le_rfl ht ht
  dsimp only [W] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-α * t)).le
  have hL : V t * Real.exp (α * t) * Real.exp (-α * t) = V t := by
    rw [mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
  have hR : V t₀ * Real.exp (α * t₀) * Real.exp (-α * t) = V t₀ * Real.exp (-α * (t - t₀)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

private lemma tendsto_zero_of_norm_le_mul_exp {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (K t₀ γ : ℝ) (hγ : 0 < γ)
    (hf : ∀ t ≥ t₀, ‖f t‖ ≤ K * Real.exp (-γ * (t - t₀))) :
    Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (-γ * (t - t₀))) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hγ) (tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀))))).const_mul K
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hf t ht) hlim

/-- **Corollary 1** (`\label{crl:Corolario}`, lines 557–623, repaired Eq. (46)):
Once the sliding mode `s(t) = x₁(t) + S₂ x̂₂(t) = 0` is established (`t ≥ t₀`), if there exists
a symmetric positive-definite matrix `P₂ > 0` solving `P₂ Ā₂₂ + Ā₂₂ᵀ P₂ = -I`, the interval
Razumikhin condition `∀ θ ∈ [t - τ(t), t], ‖x(θ)‖ ≤ φ ‖x(t)‖` holds, the predictor-residual
feedback gain satisfies `q := τMax * δ̄ * M * φ < 1`, and the parametric uncertainty bound `δ̄`
satisfies the repaired small-gain inequality
`δ̄ < (1 - q) / (2 φ λ_max(P₂) (1 + r̄) √(1 + ‖S₂‖²) M)`,
then all four trajectories `x̂₂(t)`, `x₁(t)`, `x̃₂(t) = x₂(t) - x̂₂(t)`, and `x₂(t)` decay
exponentially to `0` as `t → ∞`. -/
theorem sliding_mode_asymptotic_stability {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    [Fintype h] [DecidableEq h]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    (S₂ : Matrix n₁ n₂ ℝ) (P₂ : Matrix n₂ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar τMax : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h}
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {t₀ deltaBar φ M : ℝ}
    (hP₂ : P₂.PosDef)
    (hlyap : P₂ * aBar22 A₂₂ A₂₁ S₂ + (aBar22 A₂₂ A₂₁ S₂)ᵀ * P₂ = -1)
    (hτ : IsAdmissibleDelay τ rBar)
    (hτ_max : ∀ t ≥ t₀, τ t ≤ τMax)
    (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hφ : 1 < φ) (hM : 0 < M)
    (hkernel : ∀ s ∈ Set.Icc (0 : ℝ) τMax, ‖NormedSpace.exp (s • A₂₂) * D₂‖ ≤ M)
    (hq : τMax * deltaBar * M * φ < 1)
    (hdelta_small :
      deltaBar < (1 - τMax * deltaBar * M * φ) /
        (2 * φ * hP₂.isHermitian.maxEigenvalue *
          (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M))
    (hslide : ∀ t ≥ t₀, slidingVar S₂ (x₁ t) (xHat₂ t) = 0)
    (hxHat₂_deriv : ∀ t ≥ t₀,
      HasDerivAt xHat₂
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) +
          zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t)
    (hpred_err : ∀ t ≥ t₀,
      predErrorX2 x₂ xHat₂ t =
        ∫ θ in (t - τ t)..t,
          mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ))
    (hint_norm : ∀ t ≥ t₀,
      IntervalIntegrable
        (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
          (δ (packState (x₁ θ) (x₂ θ)) θ)‖)
        volume (t - τ t) t)
    (hdelay_interval : ∀ t ≥ t₀, ∀ θ ∈ Set.Icc (t - τ t) t,
      ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) :
    ∃ C > 0, ∃ γ > 0,
      (∀ t ≥ t₀, ‖xHat₂ t‖ ≤ C * Real.exp (-γ * (t - t₀))) ∧
      (∀ t ≥ t₀, ‖x₁ t‖ ≤ ‖S₂‖ * C * Real.exp (-γ * (t - t₀))) ∧
      (∀ t ≥ t₀, ‖predErrorX2 x₂ xHat₂ t‖ ≤
        (τMax * deltaBar * M * φ * Real.sqrt (1 + ‖S₂‖ ^ 2) /
          (1 - τMax * deltaBar * M * φ)) * C * Real.exp (-γ * (t - t₀))) ∧
      (∀ t ≥ t₀, ‖x₂ t‖ ≤
        (1 + τMax * deltaBar * M * φ * Real.sqrt (1 + ‖S₂‖ ^ 2) /
          (1 - τMax * deltaBar * M * φ)) * C * Real.exp (-γ * (t - t₀))) ∧
      Tendsto xHat₂ atTop (𝓝 0) ∧
      Tendsto x₁ atTop (𝓝 0) ∧
      Tendsto (predErrorX2 x₂ xHat₂) atTop (𝓝 0) ∧
      Tendsto x₂ atTop (𝓝 0) := by
  let lMax : ℝ := hP₂.isHermitian.maxEigenvalue
  let lMin : ℝ := hP₂.isHermitian.minEigenvalue
  have hlMin_pos : 0 < lMin := hP₂.minEigenvalue_pos
  have hlMax_pos : 0 < lMax :=
    hlMin_pos.trans_le hP₂.isHermitian.minEigenvalue_le_maxEigenvalue
  let q : ℝ := τMax * deltaBar * M * φ
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq
  have hτMax_nn : 0 ≤ τMax := (hτ.2.2.1 t₀).trans (hτ_max t₀ le_rfl)
  have hq_nn : 0 ≤ q := by
    have : 0 < deltaBar := hδ.1
    dsimp only [q]
    positivity
  have hbounds := sliding_affine_bounds A₂₂ D₂ S₂ hτ hτ_max hδ.1.le le_rfl
    (fun x t ↦ by simpa only [add_zero] using hδ.2 x t) (zero_lt_one.trans hφ).le
    hM hkernel hq hslide hpred_err hint_norm hdelay_interval
  have hslide_x₁ : ∀ t ≥ t₀, x₁ t = -mulVecE S₂ (xHat₂ t) := by
    intro t ht
    have hs0 := hslide t ht
    rw [slidingVar_def] at hs0
    exact eq_neg_of_add_eq_zero_left hs0
  let βM : ℝ := 2 * φ * deltaBar * (1 + rBar) *
    (Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - q)) * M
  have hdenom_pos : 0 < 2 * φ * lMax * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M := by
    have : 0 < rBar := hτ.1
    positivity
  have hβM_lt : βM < 1 / lMax := by
    have hd := (lt_div_iff₀ hdenom_pos).mp hdelta_small
    have hmul : βM * lMax =
        (deltaBar * (2 * φ * lMax * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M)) / (1 - q) := by
      dsimp only [βM]; field_simp [h1mq_pos.ne']
    rw [lt_div_iff₀ hlMax_pos, hmul, div_lt_one h1mq_pos]; exact hd
  let κ : ℝ := lMax * (1 / lMax - βM)
  have hκ_pos : 0 < κ := mul_pos hlMax_pos (sub_pos.mpr hβM_lt)
  let α : ℝ := κ / lMax
  have hα_pos : 0 < α := div_pos hκ_pos hlMax_pos
  let V₂ : ℝ → ℝ := fun t ↦ lyapunovQuad P₂ (xHat₂ t)
  let V₂' : ℝ → ℝ := fun t ↦
    -‖xHat₂ t‖ ^ 2 + 2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ
      (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫
  have hV₂_deriv : ∀ t ≥ t₀, HasDerivAt V₂ (V₂' t) t := by
    intro t ht
    have hdyn : HasDerivAt xHat₂
        (mulVecE (aBar22 A₂₂ A₂₁ S₂) (xHat₂ t) +
          zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t := by
      refine (hxHat₂_deriv t ht).congr_deriv ?_
      rw [closedLoop_xHat2_rhs_eq A₂₁ A₂₂ S₂ (x₁ t) (xHat₂ t), hslide t ht,
        mulVecE_zero, zero_add]
    exact hasDerivAt_lyapunovQuad_of_lyapunovEq P₂ (aBar22 A₂₂ A₂₁ S₂)
      hP₂.isHermitian.isSymm hlyap hdyn
  have hV₂_ineq : ∀ t ≥ t₀, V₂' t ≤ -α * V₂ t := by
    intro t ht
    have hzeta := (hbounds t ht).2.2
    simp only [mul_zero, zero_div, add_zero] at hzeta
    have h2inner :
        2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫ ≤
          lMax * ‖xHat₂ t‖ ^ 2 * βM :=
      (two_inner_mulVecE_le_affine hP₂ lMax rfl (xHat₂ t) _
        (hzeta.trans_eq (add_zero _).symm)).trans_eq (by dsimp only [βM, q]; ring)
    have hdiag : -lMax * ‖xHat₂ t‖ ^ 2 * (1 / lMax - βM) =
        -‖xHat₂ t‖ ^ 2 + lMax * ‖xHat₂ t‖ ^ 2 * βM := by field_simp [hlMax_pos.ne']; ring
    have hup := lyapunovQuad_le_lambdaMax_mul_norm_sq hP₂.isHermitian (xHat₂ t)
    have h3 : -κ * ‖xHat₂ t‖ ^ 2 ≤ -α * V₂ t := by
      have hα_mul := mul_le_mul_of_nonneg_left hup hα_pos.le
      have hα_eq : α * (lMax * ‖xHat₂ t‖ ^ 2) = κ * ‖xHat₂ t‖ ^ 2 := by
        dsimp only [α]; field_simp [hlMax_pos.ne']
      linarith
    have hV2_step : V₂' t ≤ -κ * ‖xHat₂ t‖ ^ 2 := by
      change -‖xHat₂ t‖ ^ 2 + 2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ
        (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫ ≤ -κ * ‖xHat₂ t‖ ^ 2
      dsimp only [κ]; linarith
    exact hV2_step.trans h3
  have hdecay := exponential_decay_of_deriv_le_neg_mul hV₂_deriv hV₂_ineq
  let C : ℝ := Real.sqrt ((V₂ t₀ + 1) / lMin)
  let γ : ℝ := α / 2
  have hV₂_nonneg : 0 ≤ V₂ t₀ :=
    (mul_nonneg hlMin_pos.le (sq_nonneg ‖xHat₂ t₀‖)).trans
      (lambdaMin_mul_norm_sq_le_lyapunovQuad hP₂.isHermitian (xHat₂ t₀))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos (by linarith) hlMin_pos)
  have hγ_pos : 0 < γ := half_pos hα_pos
  have hxHat₂_bound : ∀ t ≥ t₀, ‖xHat₂ t‖ ≤ C * Real.exp (-γ * (t - t₀)) := by
    intro t ht
    have hVt_le : V₂ t ≤ (V₂ t₀ + 1) * Real.exp (-α * (t - t₀)) :=
      (hdecay t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    have hexp_sq : (Real.exp (-γ * (t - t₀))) ^ 2 = Real.exp (-α * (t - t₀)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [γ]; ring
    have hsqrt_le : Real.sqrt (V₂ t) ≤ Real.sqrt (V₂ t₀ + 1) * Real.exp (-γ * (t - t₀)) := by
      calc Real.sqrt (V₂ t)
          ≤ Real.sqrt ((V₂ t₀ + 1) * Real.exp (-α * (t - t₀))) := Real.sqrt_le_sqrt hVt_le
        _ = Real.sqrt (V₂ t₀ + 1) * Real.sqrt ((Real.exp (-γ * (t - t₀))) ^ 2) := by
            rw [← hexp_sq, Real.sqrt_mul (by linarith)]
        _ = Real.sqrt (V₂ t₀ + 1) * Real.exp (-γ * (t - t₀)) := by
            rw [Real.sqrt_sq (Real.exp_pos _).le]
    calc ‖xHat₂ t‖ ≤ Real.sqrt (V₂ t) / Real.sqrt lMin :=
          norm_le_sqrt_lyapunovQuad_div hP₂ (xHat₂ t)
      _ ≤ (Real.sqrt (V₂ t₀ + 1) * Real.exp (-γ * (t - t₀))) / Real.sqrt lMin :=
          div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg lMin)
      _ = C * Real.exp (-γ * (t - t₀)) := by
          dsimp only [C]; rw [Real.sqrt_div (by linarith), div_mul_eq_mul_div]
  have hx₁_bound : ∀ t ≥ t₀, ‖x₁ t‖ ≤ ‖S₂‖ * C * Real.exp (-γ * (t - t₀)) := fun t ht ↦ by
    calc ‖x₁ t‖ = ‖mulVecE S₂ (xHat₂ t)‖ := by rw [hslide_x₁ t ht, norm_neg]
      _ ≤ ‖S₂‖ * (C * Real.exp (-γ * (t - t₀))) :=
          (norm_mulVecE_le S₂ _).trans (mul_le_mul_of_nonneg_left (hxHat₂_bound t ht)
            (norm_nonneg S₂))
      _ = _ := by ring
  let cErr : ℝ := q * Real.sqrt (1 + ‖S₂‖ ^ 2) / (1 - q)
  have herr_bound : ∀ t ≥ t₀, ‖predErrorX2 x₂ xHat₂ t‖ ≤ cErr * C * Real.exp (-γ * (t - t₀)) := by
    intro t ht
    have herr := (hbounds t ht).1
    have hx := (hbounds t ht).2.1
    simp only [mul_zero, zero_mul, zero_div, add_zero] at herr hx
    exact (herr.trans (mul_le_mul_of_nonneg_left (hx.trans
      (mul_le_mul_of_nonneg_left (hxHat₂_bound t ht) (by positivity))) hq_nn)).trans_eq
      (by dsimp only [cErr, q]; ring)
  have hx₂_bound : ∀ t ≥ t₀, ‖x₂ t‖ ≤ (1 + cErr) * C * Real.exp (-γ * (t - t₀)) := by
    intro t ht
    have hsplit : x₂ t = xHat₂ t + predErrorX2 x₂ xHat₂ t := by rw [predErrorX2_apply]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans
      ((add_le_add (hxHat₂_bound t ht) (herr_bound t ht)).trans_eq (by ring))
  exact ⟨C, hC_pos, γ, hγ_pos, hxHat₂_bound, hx₁_bound, herr_bound, hx₂_bound,
    tendsto_zero_of_norm_le_mul_exp xHat₂ C t₀ γ hγ_pos hxHat₂_bound,
    tendsto_zero_of_norm_le_mul_exp x₁ (‖S₂‖ * C) t₀ γ hγ_pos hx₁_bound,
    tendsto_zero_of_norm_le_mul_exp (predErrorX2 x₂ xHat₂) (cErr * C) t₀ γ hγ_pos herr_bound,
    tendsto_zero_of_norm_le_mul_exp x₂ ((1 + cErr) * C) t₀ γ hγ_pos hx₂_bound⟩

/-- **Affine-uncertainty ultimate boundedness (`main.tex` line 624)**:
when the linear parametric uncertainty bound `‖δ(x, t)‖ ≤ δ̄ ‖x‖` is relaxed to the affine
bound `‖δ(x, t)‖ ≤ δ̄₁ ‖x‖ + δ̄₂` (`δ̄₁ ≥ 0`, `δ̄₂ ≥ 0`) on the sliding manifold `s ≡ 0`,
under the same small-gain condition on `δ̄₁` as Corollary 1, `x̂₂(t)` converges exponentially to
the explicit ultimate ball of radius
`R = 2 λ_max(P₂)² (1 + r̄) M δ̄₂ / (κ λ_min(P₂) (1 - q₁))`,
with `Filter.limsup (fun t ↦ ‖x̂₂(t)‖) Filter.atTop ≤ R`. -/
theorem lyapunovQuad_ultimatelyBounded_of_affine_uncertainty {n₁ n₂ h : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    [Fintype h] [DecidableEq h]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    (S₂ : Matrix n₁ n₂ ℝ) (P₂ : Matrix n₂ n₂ ℝ)
    {τ : ℝ → ℝ} {rBar τMax : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h}
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {t₀ deltaBar₁ deltaBar₂ φ M : ℝ}
    (hP₂ : P₂.PosDef)
    (hlyap : P₂ * aBar22 A₂₂ A₂₁ S₂ + (aBar22 A₂₂ A₂₁ S₂)ᵀ * P₂ = -1)
    (hτ : IsAdmissibleDelay τ rBar)
    (hτ_max : ∀ t ≥ t₀, τ t ≤ τMax)
    (hδ₁ : 0 ≤ deltaBar₁) (hδ₂ : 0 ≤ deltaBar₂)
    (hδ : ∀ (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ),
      ‖δ x t‖ ≤ deltaBar₁ * ‖x‖ + deltaBar₂)
    (hφ : 1 < φ) (hM : 0 < M)
    (hkernel : ∀ s ∈ Set.Icc (0 : ℝ) τMax, ‖NormedSpace.exp (s • A₂₂) * D₂‖ ≤ M)
    (hq : τMax * deltaBar₁ * M * φ < 1)
    (hdelta_small :
      deltaBar₁ < (1 - τMax * deltaBar₁ * M * φ) /
        (2 * φ * hP₂.isHermitian.maxEigenvalue *
          (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M))
    (hslide : ∀ t ≥ t₀, slidingVar S₂ (x₁ t) (xHat₂ t) = 0)
    (hxHat₂_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn xHat₂ a b)
    (hxHat₂_deriv : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      HasDerivAt xHat₂
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) +
          zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t)
    (hpred_err : ∀ t ≥ t₀,
      predErrorX2 x₂ xHat₂ t =
        ∫ θ in (t - τ t)..t,
          mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ))
    (hint_norm : ∀ t ≥ t₀,
      IntervalIntegrable
        (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
          (δ (packState (x₁ θ) (x₂ θ)) θ)‖)
        volume (t - τ t) t)
    (hdelay_interval : ∀ t ≥ t₀, ∀ θ ∈ Set.Icc (t - τ t) t,
      ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) :
    ∃ γ > 0, ∃ R ≥ 0,
      R = 2 * hP₂.isHermitian.maxEigenvalue ^ 2 * (1 + rBar) * M * deltaBar₂ /
        ((1 - 2 * φ * deltaBar₁ * hP₂.isHermitian.maxEigenvalue * (1 + rBar) *
            Real.sqrt (1 + ‖S₂‖ ^ 2) * M / (1 - τMax * deltaBar₁ * M * φ)) *
          hP₂.isHermitian.minEigenvalue * (1 - τMax * deltaBar₁ * M * φ)) ∧
      (∀ t ≥ t₀,
        ‖xHat₂ t‖ ≤
          Real.exp (-γ * (t - t₀)) *
            Real.sqrt (lyapunovQuad P₂ (xHat₂ t₀) / hP₂.isHermitian.minEigenvalue) +
          R * (1 - Real.exp (-γ * (t - t₀)))) ∧
      (∀ t ≥ t₀,
        ‖xHat₂ t‖ ≤
          Real.exp (-γ * (t - t₀)) *
            Real.sqrt (lyapunovQuad P₂ (xHat₂ t₀) / hP₂.isHermitian.minEigenvalue) + R) ∧
      Filter.limsup (fun t ↦ ‖xHat₂ t‖) Filter.atTop ≤ R := by
  let lMax : ℝ := hP₂.isHermitian.maxEigenvalue
  let lMin : ℝ := hP₂.isHermitian.minEigenvalue
  have hlMin_pos : 0 < lMin := hP₂.minEigenvalue_pos
  have hlMax_pos : 0 < lMax :=
    hlMin_pos.trans_le hP₂.isHermitian.minEigenvalue_le_maxEigenvalue
  let q₁ : ℝ := τMax * deltaBar₁ * M * φ
  have h1mq_pos : 0 < 1 - q₁ := sub_pos.mpr hq
  have hτMax_nn : 0 ≤ τMax := (hτ.2.2.1 t₀).trans (hτ_max t₀ le_rfl)
  have hrBar_pos : 0 < rBar := hτ.1
  have hbounds := sliding_affine_bounds A₂₂ D₂ S₂ hτ hτ_max hδ₁ hδ₂ hδ
    (zero_lt_one.trans hφ).le hM hkernel hq hslide hpred_err hint_norm hdelay_interval
  let κ : ℝ :=
    1 - 2 * φ * deltaBar₁ * lMax * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M / (1 - q₁)
  have hdenom_pos : 0 < 2 * φ * lMax * (1 + rBar) * Real.sqrt (1 + ‖S₂‖ ^ 2) * M := by positivity
  have hκ_pos : 0 < κ := by
    have hd := (lt_div_iff₀ hdenom_pos).mp hdelta_small
    have hlt : 2 * φ * deltaBar₁ * lMax * (1 + rBar) *
        Real.sqrt (1 + ‖S₂‖ ^ 2) * M / (1 - q₁) < 1 := (div_lt_one h1mq_pos).mpr (by linarith)
    dsimp only [κ]; linarith
  let b₀ : ℝ := 2 * lMax * (1 + rBar) * M * deltaBar₂ / (1 - q₁)
  have hb₀_nn : 0 ≤ b₀ := by positivity
  let V₂ : ℝ → ℝ := fun t ↦ lyapunovQuad P₂ (xHat₂ t)
  have hV₂_nn : ∀ t : ℝ, 0 ≤ V₂ t := fun t ↦
    (mul_nonneg hlMin_pos.le (sq_nonneg ‖xHat₂ t‖)).trans
      (lambdaMin_mul_norm_sq_le_lyapunovQuad hP₂.isHermitian (xHat₂ t))
  have hV₂_ac : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn V₂ a b := by
    intro a b ha hab
    have hsmooth : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ n₂ ↦ lyapunovQuad P₂ y) :=
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ n₂)).contDiff.comp
        (contDiff_id.prodMk (mulVecECLM P₂).contDiff)).of_le le_top
    exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
      (((hxHat₂_ac a b ha hab).absolutelyContinuousOnInterval hab).comp_of_contDiffAt
        fun _ _ ↦ hsmooth.contDiffAt)
  let m : ℝ := κ / (2 * lMax)
  have hm : 0 < m := div_pos hκ_pos (by positivity)
  let B : ℝ := b₀ / (2 * Real.sqrt lMin)
  have hB : 0 ≤ B := div_nonneg hb₀_nn (by positivity)
  have hV₂_ineq : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      (1 / 2) * deriv V₂ t ≤ -m * V₂ t + B * Real.sqrt (V₂ t) := by
    refine ae_restrict_Ici_of_forall_Icc fun b _ ↦ ?_
    have hxHat₂_deriv_b :=
      ae_restrict_of_ae_restrict_of_subset (fun _ (ht : _ ∈ Set.Icc t₀ b) ↦ ht.1) hxHat₂_deriv
    filter_upwards [ae_restrict_mem measurableSet_Icc, hxHat₂_deriv_b] with
      t htmem hxHat₂_t
    have ht : t₀ ≤ t := htmem.1
    have hdyn : HasDerivAt xHat₂
        (mulVecE (aBar22 A₂₂ A₂₁ S₂) (xHat₂ t) +
          zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t := by
      refine hxHat₂_t.congr_deriv ?_
      rw [closedLoop_xHat2_rhs_eq A₂₁ A₂₂ S₂ (x₁ t) (xHat₂ t), hslide t ht,
        mulVecE_zero, zero_add]
    have hdV₂ := hasDerivAt_lyapunovQuad_of_lyapunovEq P₂ (aBar22 A₂₂ A₂₁ S₂)
      hP₂.isHermitian.isSymm hlyap hdyn
    have h2inner :
        2 * ⟪xHat₂ t, mulVecE P₂ (zetaTwo A₂₂ D₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t)⟫ ≤
          (1 - κ) * ‖xHat₂ t‖ ^ 2 + b₀ * ‖xHat₂ t‖ :=
      (two_inner_mulVecE_le_affine hP₂ lMax rfl (xHat₂ t) _ (hbounds t ht).2.2).trans_eq
        (by dsimp only [κ, b₀]; ring)
    have hdV₂_le : deriv V₂ t ≤ -κ * ‖xHat₂ t‖ ^ 2 + b₀ * ‖xHat₂ t‖ := by
      rw [hdV₂.deriv]; linarith
    have hquad_up := lyapunovQuad_le_lambdaMax_mul_norm_sq hP₂.isHermitian (xHat₂ t)
    have hterm_quad : -κ * ‖xHat₂ t‖ ^ 2 ≤ -(κ / lMax) * V₂ t := by
      have h1 := mul_le_mul_of_nonneg_left hquad_up (div_nonneg hκ_pos.le hlMax_pos.le)
      have h2 : (κ / lMax) * (lMax * ‖xHat₂ t‖ ^ 2) = κ * ‖xHat₂ t‖ ^ 2 := by
        field_simp [hlMax_pos.ne']
      linarith
    have hterm_lin : b₀ * ‖xHat₂ t‖ ≤ (b₀ / Real.sqrt lMin) * Real.sqrt (V₂ t) :=
      (mul_le_mul_of_nonneg_left (norm_le_sqrt_lyapunovQuad_div hP₂ (xHat₂ t)) hb₀_nn).trans_eq
        (by ring)
    have hhalf : (1 / 2 : ℝ) * (-(κ / lMax) * V₂ t + (b₀ / Real.sqrt lMin) * Real.sqrt (V₂ t)) =
        -m * V₂ t + B * Real.sqrt (V₂ t) := by
      dsimp only [m, B]; ring
    exact (mul_le_mul_of_nonneg_left (hdV₂_le.trans (add_le_add hterm_quad hterm_lin))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq hhalf
  let R : ℝ :=
    2 * lMax ^ 2 * (1 + rBar) * M * deltaBar₂ / (κ * lMin * (1 - q₁))
  have hR_nn : 0 ≤ R := by positivity
  have hR_eq_B : (B / m) / Real.sqrt lMin = R := by
    have hsq_lMin : Real.sqrt lMin * Real.sqrt lMin = lMin := Real.mul_self_sqrt hlMin_pos.le
    dsimp only [B, m, b₀, R]
    field_simp [hκ_pos.ne', hlMax_pos.ne', (Real.sqrt_pos.mpr hlMin_pos).ne',
      hlMin_pos.ne', h1mq_pos.ne']
    nlinarith [hsq_lMin]
  have hexp_env : ∀ t ≥ t₀,
      ‖xHat₂ t‖ ≤
        Real.exp (-m * (t - t₀)) * Real.sqrt (V₂ t₀ / lMin) +
          R * (1 - Real.exp (-m * (t - t₀))) := by
    intro t ht
    have hcmp := ODE.sqrt_le_exp_add_div_of_ac_deriv_le_Icc ht hm hB
      (fun s _ ↦ hV₂_nn s) (hV₂_ac t₀ t le_rfl ht)
      (ae_restrict_of_ae_restrict_of_subset
        (fun _ (ht' : _ ∈ Set.Icc t₀ t) ↦ ht'.1) hV₂_ineq)
      t ⟨ht, le_rfl⟩
    have hdiv := div_le_div_of_nonneg_right hcmp (Real.sqrt_nonneg lMin)
    have hsqrt_t₀ := (Real.sqrt_div (hV₂_nn t₀) lMin).symm
    calc ‖xHat₂ t‖ ≤ Real.sqrt (V₂ t) / Real.sqrt lMin :=
          norm_le_sqrt_lyapunovQuad_div hP₂ (xHat₂ t)
      _ ≤ (Real.exp (-m * (t - t₀)) * Real.sqrt (V₂ t₀) +
            (B / m) * (1 - Real.exp (-m * (t - t₀)))) / Real.sqrt lMin := hdiv
      _ = Real.exp (-m * (t - t₀)) * (Real.sqrt (V₂ t₀) / Real.sqrt lMin) +
            ((B / m) / Real.sqrt lMin) * (1 - Real.exp (-m * (t - t₀))) := by ring
      _ = Real.exp (-m * (t - t₀)) * Real.sqrt (V₂ t₀ / lMin) +
            R * (1 - Real.exp (-m * (t - t₀))) := by rw [hsqrt_t₀, hR_eq_B]
  have hexp_add : ∀ t ≥ t₀,
      ‖xHat₂ t‖ ≤ Real.exp (-m * (t - t₀)) * Real.sqrt (V₂ t₀ / lMin) + R := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-m * (t - t₀)) := Real.exp_pos _
    have hR_le : R * (1 - Real.exp (-m * (t - t₀))) ≤ R * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hR_nn
    linarith [hexp_env t ht]
  have hlimsup : limsup (fun t ↦ ‖xHat₂ t‖) atTop ≤ R := by
    let g : ℝ → ℝ := fun t ↦
      Real.exp (-m * (t - t₀)) * Real.sqrt (V₂ t₀ / lMin) + R * (1 - Real.exp (-m * (t - t₀)))
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-m * (t - t₀))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hm)
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀))))
    have hg_lim : Tendsto g atTop (𝓝 R) := by
      have h := (hexp_lim.mul_const (Real.sqrt (V₂ t₀ / lMin))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul R)
      simpa only [g, zero_mul, sub_zero, mul_one, zero_add] using h
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖xHat₂ t‖) :=
      isCoboundedUnder_le_of_eventually_le (l := atTop) (x := (0 : ℝ))
        (Eventually.of_forall fun t ↦ norm_nonneg (xHat₂ t))
    exact (limsup_le_limsup (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hexp_env t ht)
      hcobdd hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq
  refine ⟨m, hm, R, hR_nn, rfl, hexp_env, hexp_add, hlimsup⟩

end AsymptoticStability

end Papers.arxiv_2507_21281

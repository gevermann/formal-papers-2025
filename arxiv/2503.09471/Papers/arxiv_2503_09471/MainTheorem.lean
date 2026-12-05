module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.LyapunovOperators

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quadratic Cone-Lyapunov Estimates, Dissipation, and Theorem 1 Solution Bound

Formalizes the quadratic Lyapunov functional, differential dissipation identity, Grönwall decay
estimate, and whole-space quantitative solution bound of Section III (`main.tex` lines 257–515)
of Atamas, Dashkovskiy, and Slynko (`arXiv:2503.09471v1`):
* Quadratic Lyapunov functional `lyapunovQuadForm` (`\eqref{SLF}`) and its Collatz fixed-point
  instantiation `integralGainLyapunov`.
* Upper quadratic bound `integralGainLyapunov_le` (`\eqref{Ineq1}`) and cone-coercive lower bound
  `integralGainLyapunov_ge` (`\eqref{Ineq2}`).
* Variation-of-constants dissipation identity `integralGainLyapunov_traj_ac_and_ae_hasDerivAt`
  (`\eqref{DUMFL}`, `\eqref{DLF}`) and Grönwall decay `integralGainLyapunov_traj_le_exp`
  (`\eqref{Ineq3}`).
* Cone-trajectory bound `norm_trajFrom_cone_le` and Theorem 1
  whole-space solution norm bound `mainTheorem_estimate` (`\eqref{estimate-for-solutions}`).
* Qualitative stability criteria (`mainTheorem_stable`, `mainTheorem_asymptoticallyStable`,
  `mainTheorem_uniformlyAsymptoticallyStable`) and Corollary 1 are proved
  in `Papers.arxiv_2503_09471.StabilityCriteria`.

## Main declarations

* `Papers.arxiv_2503_09471.lyapunovQuadForm`,
  `Papers.arxiv_2503_09471.integralGainLyapunov`,
  `Papers.arxiv_2503_09471.integralGainLyapunov_le`,
  `Papers.arxiv_2503_09471.integralGainLyapunov_ge`,
  `Papers.arxiv_2503_09471.integralGainLyapunov_traj_ac_and_ae_hasDerivAt`,
  `Papers.arxiv_2503_09471.integralGainLyapunov_traj_le_exp`,
  `Papers.arxiv_2503_09471.norm_trajFrom_cone_le`,
  `Papers.arxiv_2503_09471.mainTheorem_estimate`,
  `Papers.arxiv_2503_09471.mainTheorem_estimate_selfadjoint`.

## Source correspondence

* `main.tex` lines 257–270 (`Theorem \ref{th:main-result}`, `\eqref{estimate-for-solutions}`):
  `mainTheorem_estimate`, `mainTheorem_estimate_selfadjoint`.
* `main.tex` lines 300–515 (`\eqref{SLF}`, `\eqref{DUMFL}`, `\eqref{DLF}`, `\eqref{Ineq1}`,
  `\eqref{Ineq2}`, `\eqref{Ineq3}`): `lyapunovQuadForm`, `integralGainLyapunov`,
  `integralGainLyapunov_le`, `integralGainLyapunov_ge`,
  `integralGainLyapunov_traj_ac_and_ae_hasDerivAt`, `integralGainLyapunov_traj_le_exp`,
  `norm_trajFrom_cone_le`.

## Formalization Notes

* In Step 3 (`main.tex` line 469), the displayed intermediate lower bound swaps `γ_i` and `δ_i`
  as `δ_i²(t) ∫_t^∞ q_i(s) γ_i²(s) ds`, whereas `\eqref{weights_q_i}` (`main.tex` line 224),
  `phiWeight`, and `IsDecoupledEvolutionBound.norm_apply_ge` have the exact factor
  `φ_i(t) = γ_i²(t) ∫_t^∞ q_i(s) δ_i²(s) ds`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

/-! ### 1. Quadratic Lyapunov Function and Two-Sided Bounds (`\eqref{Ineq1}`, `\eqref{Ineq2}`) -/

section LyapunovQuadratic

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Quadratic Lyapunov function (`\eqref{SLF}`) on `WithLp 2 (H₁ × H₂)` associated with operator
families `P₁₁`, `P₁₂`, and `P₂₂`:
`v(t, x₁, x₂) = ⟪x₁, P₁₁(t) x₁⟫ + 2 ⟪x₁, P₁₂(t) x₂⟫ + ⟪x₂, P₂₂(t) x₂⟫`. -/
@[expose] noncomputable def lyapunovQuadForm
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₁₂ : ℝ → H₂ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (t : ℝ) (x : WithLp 2 (H₁ × H₂)) : ℝ :=
  ⟪x.fst, P₁₁ t x.fst⟫_ℝ + 2 * ⟪x.fst, P₁₂ t x.snd⟫_ℝ + ⟪x.snd, P₂₂ t x.snd⟫_ℝ

theorem lyapunovQuadForm_def
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₁₂ : ℝ → H₂ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (t : ℝ) (x : WithLp 2 (H₁ × H₂)) :
    lyapunovQuadForm P₁₁ P₁₂ P₂₂ t x =
      ⟪x.fst, P₁₁ t x.fst⟫_ℝ + 2 * ⟪x.fst, P₁₂ t x.snd⟫_ℝ + ⟪x.snd, P₂₂ t x.snd⟫_ℝ := rfl

theorem lyapunovQuadForm_zero
    (P₁₁ : ℝ → H₁ →L[ℝ] H₁) (P₁₂ : ℝ → H₂ →L[ℝ] H₁) (P₂₂ : ℝ → H₂ →L[ℝ] H₂) (t : ℝ) :
    lyapunovQuadForm P₁₁ P₁₂ P₂₂ t 0 = 0 := by
  simp [lyapunovQuadForm]

/-- Quadratic Lyapunov function constructed from the Collatz fixed-point operator triple
`(lyapunovOp11, lyapunovOp12, lyapunovOp22)` on `[t₀, ∞)`. -/
@[expose] noncomputable def integralGainLyapunov [CompleteSpace H₁] [CompleteSpace H₂]
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (t₀ t : ℝ) (x : WithLp 2 (H₁ × H₂)) : ℝ :=
  lyapunovQuadForm
    (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀)
    (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀)
    (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) t x

theorem integralGainLyapunov_def [CompleteSpace H₁] [CompleteSpace H₂]
    (q₁ q₂ ω₁ ω₂ : ℝ → ℝ) (A₁₁ : ℝ → H₁ →L[ℝ] H₁) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (A₂₂ : ℝ → H₂ →L[ℝ] H₂)
    (t₀ t : ℝ) (x : WithLp 2 (H₁ × H₂)) :
    integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x =
      lyapunovQuadForm
        (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀)
        (lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀)
        (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀) t x := rfl

section UpperAndLowerBounds

variable [CompleteSpace H₁] [CompleteSpace H₂]
  {τ t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
  (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
  (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
  (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)

include h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- Quadratic upper bound `\eqref{Ineq1}` on the entire space `WithLp 2 (H₁ × H₂)`:
`v(t, x) ≤ h(t, t₀) ‖x‖²` for all `t ≥ t₀`. -/
theorem integralGainLyapunov_le {t : ℝ} (ht : t₀ ≤ t) (x : WithLp 2 (H₁ × H₂)) :
    integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x ≤
      hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x‖ ^ 2 := by
  have hp₁₁ : ‖lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
    norm_lyapunovOp11_le h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  have hp₂₂ : ‖lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
    norm_lyapunovOp22_le h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  have hp₁₂ : ‖lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ ≤
      hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
    norm_lyapunovOp12_le h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  have hh₁₂_nn : 0 ≤ hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
    hOff_nonneg (fun r hr ↦ (hq₁.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ (hq₂.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ hω₁.2 r (ht₀.trans hr)) (fun r hr ↦ hω₂.2 r (ht₀.trans hr))
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).2.1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).2.1.le) hρ ht
  have ht₁ : ⟪x.fst, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.fst⟫_ℝ ≤
      hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.fst‖ ^ 2 := by
    calc ⟪x.fst, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.fst⟫_ℝ
      _ ≤ ‖x.fst‖ * ‖lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.fst‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖x.fst‖ * (‖lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ * ‖x.fst‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖x.fst‖ * (hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.fst‖) := by gcongr
      _ = hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.fst‖ ^ 2 := by ring
  have ht₂ : ⟪x.snd, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ ≤
      hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.snd‖ ^ 2 := by
    calc ⟪x.snd, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ
      _ ≤ ‖x.snd‖ * ‖lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖x.snd‖ * (‖lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ * ‖x.snd‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖x.snd‖ * (hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.snd‖) := by gcongr
      _ = hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.snd‖ ^ 2 := by ring
  have ht₁₂ : 2 * ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ ≤
      hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by
    have h1 : ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ ≤
        hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ * ‖x.snd‖) := by
      calc ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ
        _ ≤ ‖x.fst‖ * ‖lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖x.fst‖ * (‖lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t‖ * ‖x.snd‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖x.fst‖ * (hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.snd‖) := by gcongr
        _ = hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ * ‖x.snd‖) := by ring
    have h2 : 2 * (‖x.fst‖ * ‖x.snd‖) ≤ ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
    calc 2 * ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ
      _ ≤ 2 * (hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ * ‖x.snd‖)) := by gcongr
      _ = hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (2 * (‖x.fst‖ * ‖x.snd‖)) := by ring
      _ ≤ hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hh₁₂_nn
  have hb₁ := hDiag₁_add_hOff_le_hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t
  have hb₂ := hDiag₂_add_hOff_le_hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t
  rw [integralGainLyapunov_def, lyapunovQuadForm_def, WithLp.prod_norm_sq_eq_of_L2]
  calc ⟪x.fst, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.fst⟫_ℝ +
        2 * ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ +
        ⟪x.snd, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ
    _ ≤ hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.fst‖ ^ 2 +
          hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) +
          hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.snd‖ ^ 2 := by linarith
    _ = (hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
          hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t) * ‖x.fst‖ ^ 2 +
        (hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
          hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t) * ‖x.snd‖ ^ 2 := by ring
    _ ≤ hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.fst‖ ^ 2 +
        hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * ‖x.snd‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hb₁ (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hb₂ (sq_nonneg _))
    _ = hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by ring

variable {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
  (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
  (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
  (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- Coercive quadratic lower bound `\eqref{Ineq2}` on the product cone `K₁.prodLp K₂`:
`min(φ₁(t), φ₂(t)) ‖x‖² ≤ v(t, x)` for all `x ∈ K₁.prodLp K₂` and `t ≥ t₀`. -/
theorem integralGainLyapunov_ge {t : ℝ} (ht : t₀ ≤ t) {x : WithLp 2 (H₁ × H₂)}
    (hx : x ∈ K₁.prodLp K₂) :
    min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t) * ‖x‖ ^ 2 ≤
      integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x := by
  have hx_mem := ProperCone.mem_prodLp_iff.mp hx
  have h1 := lyapunovOp11_inner_ge hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ ht hx_mem.1
  have h2 := lyapunovOp22_inner_ge hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ ht hx_mem.2
  have hp₁₂ := isConePositiveOp_lyapunovOp12 hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂
    hω₁ hω₂ ht₀ hadm hρ t ht x.snd hx_mem.2
  have h12_nn : 0 ≤ ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ :=
    hW₁.isSelfDual.mem_iff_forall_inner_nonneg.mp hx_mem.1 _ hp₁₂
  have h1' : phiWeight q₁ γ₁ δ₁ t * ‖x.fst‖ ^ 2 ≤
      ⟪x.fst, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.fst⟫_ℝ := h1
  have h2' : phiWeight q₂ γ₂ δ₂ t * ‖x.snd‖ ^ 2 ≤
      ⟪x.snd, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ := h2
  rw [integralGainLyapunov_def, lyapunovQuadForm_def, WithLp.prod_norm_sq_eq_of_L2]
  calc min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t) * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
    _ = min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t) * ‖x.fst‖ ^ 2 +
        min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t) * ‖x.snd‖ ^ 2 := by ring
    _ ≤ phiWeight q₁ γ₁ δ₁ t * ‖x.fst‖ ^ 2 + phiWeight q₂ γ₂ δ₂ t * ‖x.snd‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ ⟪x.fst, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.fst⟫_ℝ +
          2 * ⟪x.fst, lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ +
          ⟪x.snd, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x.snd⟫_ℝ := by
        linarith [h1', h2', h12_nn]

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- Nonnegativity of `integralGainLyapunov` on `K₁.prodLp K₂` for `t ≥ t₀`. -/
theorem integralGainLyapunov_nonneg {t : ℝ} (ht : t₀ ≤ t) {x : WithLp 2 (H₁ × H₂)}
    (hx : x ∈ K₁.prodLp K₂) :
    0 ≤ integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t x := by
  have hφ₁ : 0 ≤ phiWeight q₁ γ₁ δ₁ t :=
    mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (hq₁.2 s (ht₀.trans (ht.trans hs.le))).le (sq_nonneg _))
  have hφ₂ : 0 ≤ phiWeight q₂ γ₂ δ₂ t :=
    mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (hq₂.2 s (ht₀.trans (ht.trans hs.le))).le (sq_nonneg _))
  exact (mul_nonneg (le_min hφ₁ hφ₂) (sq_nonneg _)).trans
    (integralGainLyapunov_ge h₁₂ h₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ
      hW₁ hW₂ hpos₁₂ hpos₂₁ ht hx)

end UpperAndLowerBounds

end LyapunovQuadratic

/-! ### 2. Trajectory Dissipation (`\eqref{DUMFL}`, `\eqref{DLF}`) and Grönwall Decay -/

section TrajectoryDissipation

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma setIntegral_Ioi_ac_and_ae_hasDerivAt {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) {Gfun : ℝ → G}
    (hG : IntegrableOn Gfun (Ioi t₀) volume) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in Ioi t, Gfun s) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun r ↦ ∫ s in Ioi r, Gfun s) (-Gfun t) t := by
  have hτb : t₀ ≤ b := ha.trans hab
  have hG_iv : IntervalIntegrable Gfun volume t₀ b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτb).mpr (hG.mono_set Ioc_subset_Ioi_self)
  let F : ℝ → G := fun t ↦ ∫ s in t₀..t, Gfun s
  let C₀ : G := ∫ s in Ioi t₀, Gfun s
  have heq_of_le : ∀ t : ℝ, t₀ ≤ t → (∫ s in Ioi t, Gfun s) = C₀ - F t := by
    intro t ht
    have hunion : Ioi t₀ = Ioc t₀ t ∪ Ioi t := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt s t).imp (fun hst ↦ ⟨h, hst⟩) id,
        fun h ↦ h.elim And.left ht.trans_lt⟩
    have hsplit : C₀ = (∫ s in Ioc t₀ t, Gfun s) + ∫ s in Ioi t, Gfun s := by
      dsimp [C₀]; conv_lhs => rw [hunion]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
        measurableSet_Ioi (hG.mono_set Ioc_subset_Ioi_self) (hG.mono_set (Ioi_subset_Ioi ht))
    dsimp [F]
    rw [intervalIntegral.integral_of_le ht, hsplit, add_sub_cancel_left]
  have hF_ac : AbsolutelyContinuousOnInterval F a b :=
    (hG_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono
      (by rw [uIcc_of_le hab, uIcc_of_le hτb]; exact Icc_subset_Icc_left ha)
  have hCF_ac : AbsolutelyContinuousOnInterval (fun t ↦ C₀ - F t) a b := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨δ, hδ, hF_δ⟩ := (absolutelyContinuousOnInterval_iff F a b).mp hF_ac ε hε
    refine ⟨δ, hδ, fun Fp hFp hsum ↦ ?_⟩
    calc ∑ k ∈ Finset.range Fp.1, dist (C₀ - F (Fp.2 k).1) (C₀ - F (Fp.2 k).2)
      _ = ∑ k ∈ Finset.range Fp.1, dist (F (Fp.2 k).1) (F (Fp.2 k).2) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [dist_sub_left, dist_comm]
      _ < ε := hF_δ Fp hFp hsum
  refine ⟨hCF_ac.congr fun t ht ↦ ?_, ?_⟩
  · rw [uIcc_of_le hab] at ht
    exact (heq_of_le t (ha.trans ht.1)).symm
  · have hne : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), t ≠ t₀ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
      exact h0.mono fun _ ht _ ↦ ht
    have hae_F := hG_iv.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc] at hne ⊢
    filter_upwards [hae_F, hne] with t ht_d ht_ne ht_mem
    have ht_gt : t₀ < t := lt_of_le_of_ne (ha.trans ht_mem.1) (Ne.symm (ht_ne ht_mem))
    have ht_uIcc : t ∈ uIcc t₀ b := by
      rw [uIcc_of_le hτb]; exact ⟨ha.trans ht_mem.1, ht_mem.2⟩
    have hd : HasDerivAt (fun r ↦ C₀ - F r) (-Gfun t) t :=
      ((hasDerivAt_const t C₀).sub (ht_d ht_uIcc t₀ left_mem_uIcc)).congr_deriv (zero_sub _)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_gt] with r (hr : t₀ < r)
    exact heq_of_le r hr.le

private lemma ac_and_ae_hasDerivAt_clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) {W : ℝ → E →L[ℝ] F} {z : ℝ → E}
    (hW_ac : AbsolutelyContinuousOnInterval W a b)
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    {W' : ℝ → E →L[ℝ] F} {z' : ℝ → E}
    (hW_ae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt W (W' t) t)
    (hz_ae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (z' t) t) :
    AbsolutelyContinuousOnInterval (fun t ↦ W t (z t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun r ↦ W r (z r)) (W' t (z t) + W t (z' t)) t := by
  have hW_cont : ContinuousOn W (Icc a b) := by
    have h := hW_ac.continuousOn; rwa [uIcc_of_le hab] at h
  have hz_cont : ContinuousOn z (Icc a b) := by
    have h := hz_ac.continuousOn; rwa [uIcc_of_le hab] at h
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont.norm
  refine ⟨?_, ?_⟩
  · rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    let C : ℝ := max M₁ 0 + max M₂ 0 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hW_δ⟩ := (absolutelyContinuousOnInterval_iff W a b).mp hW_ac
      (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hz_δ⟩ := (absolutelyContinuousOnInterval_iff z a b).mp hz_ac
      (ε / (2 * C)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Fp hFp hsum ↦ ?_⟩
    have hsum1 := hW_δ Fp hFp (hsum.trans_le (min_le_left _ _))
    have hsum2 := hz_δ Fp hFp (hsum.trans_le (min_le_right _ _))
    have hle : ∑ k ∈ Finset.range Fp.1,
          dist (W (Fp.2 k).1 (z (Fp.2 k).1)) (W (Fp.2 k).2 (z (Fp.2 k).2)) ≤
        C * ∑ k ∈ Finset.range Fp.1, dist (W (Fp.2 k).1) (W (Fp.2 k).2) +
          C * ∑ k ∈ Finset.range Fp.1, dist (z (Fp.2 k).1) (z (Fp.2 k).2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1_mem : (Fp.2 k).1 ∈ Icc a b := by rw [← uIcc_of_le hab]; exact (hFp.1 k hk).1
      have h2_mem : (Fp.2 k).2 ∈ Icc a b := by rw [← uIcc_of_le hab]; exact (hFp.1 k hk).2
      have htri : W (Fp.2 k).1 (z (Fp.2 k).1) - W (Fp.2 k).2 (z (Fp.2 k).2) =
          (W (Fp.2 k).1 - W (Fp.2 k).2) (z (Fp.2 k).1) +
            W (Fp.2 k).2 (z (Fp.2 k).1 - z (Fp.2 k).2) := by simp [map_sub]
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, htri]
      have hC1 : ‖z (Fp.2 k).1‖ ≤ C := by
        have h' : ‖z (Fp.2 k).1‖ ≤ M₂ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₂ _ h1_mem
        dsimp [C]; linarith [le_max_left M₂ 0, le_max_right M₁ 0]
      have hC2 : ‖W (Fp.2 k).2‖ ≤ C := by
        have h' : ‖W (Fp.2 k).2‖ ≤ M₁ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₁ _ h2_mem
        dsimp [C]; linarith [le_max_left M₁ 0, le_max_right M₂ 0]
      calc ‖(W (Fp.2 k).1 - W (Fp.2 k).2) (z (Fp.2 k).1) +
              W (Fp.2 k).2 (z (Fp.2 k).1 - z (Fp.2 k).2)‖
        _ ≤ ‖(W (Fp.2 k).1 - W (Fp.2 k).2) (z (Fp.2 k).1)‖ +
              ‖W (Fp.2 k).2 (z (Fp.2 k).1 - z (Fp.2 k).2)‖ := norm_add_le _ _
        _ ≤ ‖W (Fp.2 k).1 - W (Fp.2 k).2‖ * ‖z (Fp.2 k).1‖ +
              ‖W (Fp.2 k).2‖ * ‖z (Fp.2 k).1 - z (Fp.2 k).2‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ C * ‖W (Fp.2 k).1 - W (Fp.2 k).2‖ + C * ‖z (Fp.2 k).1 - z (Fp.2 k).2‖ := by
            exact add_le_add
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _))
    have h1_lt : C * ∑ k ∈ Finset.range Fp.1, dist (W (Fp.2 k).1) (W (Fp.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum1 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    have h2_lt : C * ∑ k ∈ Finset.range Fp.1, dist (z (Fp.2 k).1) (z (Fp.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum2 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  · filter_upwards [hW_ae, hz_ae] with t hWt hzt
    exact hWt.clm_apply hzt

private lemma ac_and_ae_hasDerivAt_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    (hu_ac : AbsolutelyContinuousOnInterval u a b)
    (hv_ac : AbsolutelyContinuousOnInterval v a b)
    {u' v' : ℝ → E}
    (hu_ae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (u' t) t)
    (hv_ae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt v (v' t) t) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪u t, v t⟫_ℝ) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun r ↦ ⟪u r, v r⟫_ℝ) (⟪u' t, v t⟫_ℝ + ⟪u t, v' t⟫_ℝ) t := by
  have hu_cont : ContinuousOn u (Icc a b) := by
    have h := hu_ac.continuousOn; rwa [uIcc_of_le hab] at h
  have hv_cont : ContinuousOn v (Icc a b) := by
    have h := hv_ac.continuousOn; rwa [uIcc_of_le hab] at h
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont.norm
  refine ⟨?_, ?_⟩
  · rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    let C : ℝ := max M₁ 0 + max M₂ 0 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hu_δ⟩ := (absolutelyContinuousOnInterval_iff u a b).mp hu_ac
      (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hv_δ⟩ := (absolutelyContinuousOnInterval_iff v a b).mp hv_ac
      (ε / (2 * C)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Fp hFp hsum ↦ ?_⟩
    have hsum1 := hu_δ Fp hFp (hsum.trans_le (min_le_left _ _))
    have hsum2 := hv_δ Fp hFp (hsum.trans_le (min_le_right _ _))
    have hle : ∑ k ∈ Finset.range Fp.1,
          dist ⟪u (Fp.2 k).1, v (Fp.2 k).1⟫_ℝ ⟪u (Fp.2 k).2, v (Fp.2 k).2⟫_ℝ ≤
        C * ∑ k ∈ Finset.range Fp.1, dist (u (Fp.2 k).1) (u (Fp.2 k).2) +
          C * ∑ k ∈ Finset.range Fp.1, dist (v (Fp.2 k).1) (v (Fp.2 k).2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1_mem : (Fp.2 k).1 ∈ Icc a b := by rw [← uIcc_of_le hab]; exact (hFp.1 k hk).1
      have h2_mem : (Fp.2 k).2 ∈ Icc a b := by rw [← uIcc_of_le hab]; exact (hFp.1 k hk).2
      have htri : ⟪u (Fp.2 k).1, v (Fp.2 k).1⟫_ℝ - ⟪u (Fp.2 k).2, v (Fp.2 k).2⟫_ℝ =
          ⟪u (Fp.2 k).1 - u (Fp.2 k).2, v (Fp.2 k).1⟫_ℝ +
            ⟪u (Fp.2 k).2, v (Fp.2 k).1 - v (Fp.2 k).2⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [Real.dist_eq, dist_eq_norm, dist_eq_norm, htri]
      have hC1 : ‖v (Fp.2 k).1‖ ≤ C := by
        have h' : ‖v (Fp.2 k).1‖ ≤ M₂ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₂ _ h1_mem
        dsimp [C]; linarith [le_max_left M₂ 0, le_max_right M₁ 0]
      have hC2 : ‖u (Fp.2 k).2‖ ≤ C := by
        have h' : ‖u (Fp.2 k).2‖ ≤ M₁ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₁ _ h2_mem
        dsimp [C]; linarith [le_max_left M₁ 0, le_max_right M₂ 0]
      calc |⟪u (Fp.2 k).1 - u (Fp.2 k).2, v (Fp.2 k).1⟫_ℝ +
              ⟪u (Fp.2 k).2, v (Fp.2 k).1 - v (Fp.2 k).2⟫_ℝ|
        _ ≤ |⟪u (Fp.2 k).1 - u (Fp.2 k).2, v (Fp.2 k).1⟫_ℝ| +
              |⟪u (Fp.2 k).2, v (Fp.2 k).1 - v (Fp.2 k).2⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖u (Fp.2 k).1 - u (Fp.2 k).2‖ * ‖v (Fp.2 k).1‖ +
              ‖u (Fp.2 k).2‖ * ‖v (Fp.2 k).1 - v (Fp.2 k).2‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ C * ‖u (Fp.2 k).1 - u (Fp.2 k).2‖ + C * ‖v (Fp.2 k).1 - v (Fp.2 k).2‖ := by
            exact add_le_add
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _))
    have h1_lt : C * ∑ k ∈ Finset.range Fp.1, dist (u (Fp.2 k).1) (u (Fp.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum1 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    have h2_lt : C * ∑ k ∈ Finset.range Fp.1, dist (v (Fp.2 k).1) (v (Fp.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum2 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  · filter_upwards [hu_ae, hv_ae] with t hut hvt
    exact (hut.inner ℝ hvt).congr_deriv (add_comm _ _)

section LyapunovTrajectory

variable {τ t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
  (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
  (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
  (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)

include h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
private lemma lyapunovOp11_inner_symm {t : ℝ} (ht : t₀ ≤ t) (u v : H₁) :
    ⟪u, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t v⟫_ℝ =
      ⟪lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t u, v⟫_ℝ := by
  have hp₁₁ := lyapunovOp11_eq_integral h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  have hint := integrableOn_lyapunov11_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ t ht
  let φ₁ : (H₁ →L[ℝ] H₁) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ H₁ u).comp (ContinuousLinearMap.apply ℝ H₁ v)
  let φ₂ : (H₁ →L[ℝ] H₁) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ H₁ v).comp (ContinuousLinearMap.apply ℝ H₁ u)
  have hφ : φ₁ (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) =
      φ₂ (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := by
    rw [hp₁₁, ← φ₁.integral_comp_comm hint, ← φ₂.integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [φ₁, φ₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right]
    rw [real_inner_comm (evolutionOp A₁₁ s t u) (evolutionOp A₁₁ s t v),
      real_inner_comm (evolutionOp A₁₁ s t u) _,
      real_inner_comm _ (evolutionOp A₁₁ s t v)]
    ring
  calc ⟪u, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t v⟫_ℝ
    _ = φ₁ (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := rfl
    _ = φ₂ (lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := hφ
    _ = ⟪v, lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t u⟫_ℝ := rfl
    _ = ⟪lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t u, v⟫_ℝ := real_inner_comm _ _

include h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
private lemma lyapunovOp22_inner_symm {t : ℝ} (ht : t₀ ≤ t) (u v : H₂) :
    ⟪u, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t v⟫_ℝ =
      ⟪lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t u, v⟫_ℝ := by
  have hp₂₂ := lyapunovOp22_eq_integral h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
  have hint := integrableOn_lyapunov22_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ t ht
  let φ₁ : (H₂ →L[ℝ] H₂) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ H₂ u).comp (ContinuousLinearMap.apply ℝ H₂ v)
  let φ₂ : (H₂ →L[ℝ] H₂) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ H₂ v).comp (ContinuousLinearMap.apply ℝ H₂ u)
  have hφ : φ₁ (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) =
      φ₂ (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := by
    rw [hp₂₂, ← φ₁.integral_comp_comm hint, ← φ₂.integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [φ₁, φ₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right]
    rw [real_inner_comm (evolutionOp A₂₂ s t u) (evolutionOp A₂₂ s t v),
      real_inner_comm (A₁₂ s (evolutionOp A₂₂ s t u)) _,
      real_inner_comm _ (A₁₂ s (evolutionOp A₂₂ s t v))]
    ring
  calc ⟪u, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t v⟫_ℝ
    _ = φ₁ (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := rfl
    _ = φ₂ (lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t) := hφ
    _ = ⟪v, lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t u⟫_ℝ := rfl
    _ = ⟪lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t u, v⟫_ℝ := real_inner_comm _ _

include h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- Lyapunov differential dissipation identity (`\eqref{DUMFL}`, `\eqref{DLF}`) along any forward
Cauchy trajectory `x(t) = trajFrom (blockOp A₁₁ A₁₂ A₂₁ A₂₂) t₀ x₀`: on every compact subinterval
`[a, b] ⊆ [t₀, ∞)`, `t ↦ integralGainLyapunov ... t₀ t (x t)` is absolutely continuous and has
a.e. derivative `-q₁(t) ‖x₁(t)‖² - q₂(t) ‖x₂(t)‖²`. -/
theorem integralGainLyapunov_traj_ac_and_ae_hasDerivAt
    (x₀ : WithLp 2 (H₁ × H₂)) {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
    let x := trajFrom A t₀ x₀
    AbsolutelyContinuousOnInterval
        (fun t ↦ integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t (x t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt
          (fun r ↦ integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ r (x r))
          (-q₁ t * ‖(x t).fst‖ ^ 2 - q₂ t * ‖(x t).snd‖ ^ 2) t := by
  intro A x
  have hA : IsLocBochnerIntegrableFrom τ A :=
    isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  have hτa : τ ≤ a := ht₀.trans ha
  have hx_sol := isCauchySolutionFrom_trajFrom hA ht₀ x₀
  have hx_cont : ContinuousOn x (Icc a b) :=
    hx_sol.continuousOn.mono fun _ hq ↦ ha.trans hq.1
  have hAx_int : IntegrableOn (fun q ↦ A q (x q)) (Icc a b) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont.norm
    have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (hA.aestronglyMeasurable hτa hab) (hx_cont.aestronglyMeasurable measurableSet_Icc)
    refine ((hA.integrableOn_norm hτa hab).mul_const (max M 0)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have hMq : ‖x q‖ ≤ max M 0 := by
      have h' : ‖x q‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM q hq
      exact h'.trans (le_max_left M 0)
    exact ((A q).le_opNorm (x q)).trans (mul_le_mul_of_nonneg_left hMq (norm_nonneg _))
  have hx_ac_ae :
      AbsolutelyContinuousOnInterval x a b ∧
        ∀ᵐ q ∂volume.restrict (Icc a b), HasDerivAt x (A q (x q)) q :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hAx_int).mpr fun q hq ↦ by
        have hq' : x q = x₀ + ∫ u in t₀..q, A u (x u) := hx_sol.2 q (ha.trans hq.1)
        have hq0 : x a = x₀ + ∫ u in t₀..a, A u (x u) := hx_sol.2 a ha
        have hInt_t₀q : IntervalIntegrable (fun u ↦ A u (x u)) volume t₀ q := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hq.1)]
          have hc : ContinuousOn x (Icc t₀ q) :=
            hx_sol.continuousOn.mono fun _ hr ↦ hr.1
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.norm
          have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
            (hA.aestronglyMeasurable ht₀ (ha.trans hq.1))
            (hc.aestronglyMeasurable measurableSet_Icc)
          refine ((hA.integrableOn_norm ht₀ (ha.trans hq.1)).mul_const (max M 0)).mono' hm ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          have hMu : ‖x u‖ ≤ max M 0 := by
            have h' : ‖x u‖ ≤ M := by
              simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM u hu
            exact h'.trans (le_max_left M 0)
          exact ((A u).le_opNorm (x u)).trans (mul_le_mul_of_nonneg_left hMu (norm_nonneg _))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hInt_t₀q.mono_set (by
            rw [uIcc_of_le ha, uIcc_of_le (ha.trans hq.1)]
            exact Icc_subset_Icc_right hq.1))
          (hInt_t₀q.mono_set (by
            rw [uIcc_of_le hq.1, uIcc_of_le (ha.trans hq.1)]
            exact Icc_subset_Icc_left ha))
        rw [hq', hq0, ← hsplit]; abel
  have hfst_ac : AbsolutelyContinuousOnInterval (fun q ↦ (x q).fst) a b :=
    (WithLp.fstL 2 ℝ H₁ H₂).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac_ae.1
  have hsnd_ac : AbsolutelyContinuousOnInterval (fun q ↦ (x q).snd) a b :=
    (WithLp.sndL 2 ℝ H₁ H₂).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac_ae.1
  have hfst_ae : ∀ᵐ q ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ (x r).fst) (A₁₁ q (x q).fst + A₁₂ q (x q).snd) q := by
    filter_upwards [hx_ac_ae.2] with q hq
    exact ((WithLp.fstL 2 ℝ H₁ H₂).hasFDerivAt.comp_hasDerivAt q hq).congr_deriv (by
      simp [A, blockOp_apply])
  have hsnd_ae : ∀ᵐ q ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ (x r).snd) (A₂₁ q (x q).fst + A₂₂ q (x q).snd) q := by
    filter_upwards [hx_ac_ae.2] with q hq
    exact ((WithLp.sndL 2 ℝ H₁ H₂).hasFDerivAt.comp_hasDerivAt q hq).congr_deriv (by
      simp [A, blockOp_apply])
  have ⟨hΩ₁_ac, hΩ₁_ae⟩ := evolutionOp_snd_ac_and_ae_hasDerivAt h₁₁ hτa hab ht₀
  have ⟨hΩ₂_ac, hΩ₂_ae⟩ := evolutionOp_snd_ac_and_ae_hasDerivAt h₂₂ hτa hab ht₀
  let z₁ : ℝ → H₁ := fun t ↦ evolutionOp A₁₁ t₀ t (x t).fst
  let z₂ : ℝ → H₂ := fun t ↦ evolutionOp A₂₂ t₀ t (x t).snd
  have ⟨hz₁_ac, hz₁_ae_raw⟩ := ac_and_ae_hasDerivAt_clm_apply hab hΩ₁_ac hfst_ac hΩ₁_ae hfst_ae
  have ⟨hz₂_ac, hz₂_ae_raw⟩ := ac_and_ae_hasDerivAt_clm_apply hab hΩ₂_ac hsnd_ac hΩ₂_ae hsnd_ae
  have hz₁_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt z₁ (evolutionOp A₁₁ t₀ t (A₁₂ t (x t).snd)) t := by
    filter_upwards [hz₁_ae_raw] with t ht
    refine ht.congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply, map_add]
  have hz₂_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt z₂ (evolutionOp A₂₂ t₀ t (A₂₁ t (x t).fst)) t := by
    filter_upwards [hz₂_ae_raw] with t ht
    refine ht.congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply, map_add]
  let P₁₁ := lyapunovOp11 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀
  let P₂₂ := lyapunovOp22 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀
  let P₁₂ := lyapunovOp12 q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀
  let M₁₁ : ℝ → H₁ →L[ℝ] H₁ := fun s ↦
    q₁ s • (1 : H₁ →L[ℝ] H₁) + P₁₂ s ∘L A₂₁ s + (A₂₁ s).adjoint ∘L (P₁₂ s).adjoint
  let M₂₂ : ℝ → H₂ →L[ℝ] H₂ := fun s ↦
    q₂ s • (1 : H₂ →L[ℝ] H₂) + (A₁₂ s).adjoint ∘L P₁₂ s + (P₁₂ s).adjoint ∘L A₁₂ s
  let M₁₂ : ℝ → H₂ →L[ℝ] H₁ := fun s ↦ P₁₁ s ∘L A₁₂ s + (A₂₁ s).adjoint ∘L P₂₂ s
  let G₁₁ : ℝ → H₁ →L[ℝ] H₁ := fun s ↦
    (evolutionOp A₁₁ s t₀).adjoint ∘L M₁₁ s ∘L evolutionOp A₁₁ s t₀
  let G₂₂ : ℝ → H₂ →L[ℝ] H₂ := fun s ↦
    (evolutionOp A₂₂ s t₀).adjoint ∘L M₂₂ s ∘L evolutionOp A₂₂ s t₀
  let G₁₂ : ℝ → H₂ →L[ℝ] H₁ := fun s ↦
    (evolutionOp A₁₁ s t₀).adjoint ∘L M₁₂ s ∘L evolutionOp A₂₂ s t₀
  have hG₁₁_int : IntegrableOn G₁₁ (Ioi t₀) volume :=
    integrableOn_lyapunov11_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t₀ le_rfl
  have hG₂₂_int : IntegrableOn G₂₂ (Ioi t₀) volume :=
    integrableOn_lyapunov22_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t₀ le_rfl
  have hG₁₂_int : IntegrableOn G₁₂ (Ioi t₀) volume :=
    integrableOn_lyapunov12_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hω₁ hω₂ ht₀ hadm t₀ le_rfl
  let W₁₁ : ℝ → H₁ →L[ℝ] H₁ := fun t ↦ ∫ s in Ioi t, G₁₁ s
  let W₂₂ : ℝ → H₂ →L[ℝ] H₂ := fun t ↦ ∫ s in Ioi t, G₂₂ s
  let W₁₂ : ℝ → H₂ →L[ℝ] H₁ := fun t ↦ ∫ s in Ioi t, G₁₂ s
  have hW₁₁_eq (t : ℝ) (ht : t₀ ≤ t) :
      W₁₁ t = (evolutionOp A₁₁ t t₀).adjoint ∘L P₁₁ t ∘L evolutionOp A₁₁ t t₀ := by
    have hτt : τ ≤ t := ht₀.trans ht
    have hP := lyapunovOp11_eq_integral h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
    have hint := integrableOn_lyapunov11_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ hadm hρ t ht
    let conj : (H₁ →L[ℝ] H₁) →L[ℝ] (H₁ →L[ℝ] H₁) :=
      (ContinuousLinearMap.compL ℝ H₁ H₁ H₁ (evolutionOp A₁₁ t t₀).adjoint).comp
        ((ContinuousLinearMap.compL ℝ H₁ H₁ H₁).flip (evolutionOp A₁₁ t t₀))
    have hcomm := conj.integral_comp_comm hint
    change ∫ s in Ioi t, conj _ = conj (∫ s in Ioi t, _) at hcomm
    rw [← hP] at hcomm
    change W₁₁ t = conj (P₁₁ t)
    dsimp only [P₁₁]
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : t < s) ↦ ?_
    have hτs : τ ≤ s := hτt.trans hs.le
    dsimp [G₁₁, conj]
    rw [← evolutionOp_comp h₁₁ hτs hτt ht₀, ContinuousLinearMap.adjoint_comp]; rfl
  have hW₂₂_eq (t : ℝ) (ht : t₀ ≤ t) :
      W₂₂ t = (evolutionOp A₂₂ t t₀).adjoint ∘L P₂₂ t ∘L evolutionOp A₂₂ t t₀ := by
    have hτt : τ ≤ t := ht₀.trans ht
    have hP := lyapunovOp22_eq_integral h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ t ht
    have hint := integrableOn_lyapunov22_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ hadm hρ t ht
    let conj : (H₂ →L[ℝ] H₂) →L[ℝ] (H₂ →L[ℝ] H₂) :=
      (ContinuousLinearMap.compL ℝ H₂ H₂ H₂ (evolutionOp A₂₂ t t₀).adjoint).comp
        ((ContinuousLinearMap.compL ℝ H₂ H₂ H₂).flip (evolutionOp A₂₂ t t₀))
    have hcomm := conj.integral_comp_comm hint
    change ∫ s in Ioi t, conj _ = conj (∫ s in Ioi t, _) at hcomm
    rw [← hP] at hcomm
    change W₂₂ t = conj (P₂₂ t)
    dsimp only [P₂₂]
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : t < s) ↦ ?_
    have hτs : τ ≤ s := hτt.trans hs.le
    dsimp [G₂₂, conj]
    rw [← evolutionOp_comp h₂₂ hτs hτt ht₀, ContinuousLinearMap.adjoint_comp]; rfl
  have hW₁₂_eq (t : ℝ) (ht : t₀ ≤ t) :
      W₁₂ t = (evolutionOp A₁₁ t t₀).adjoint ∘L P₁₂ t ∘L evolutionOp A₂₂ t t₀ := by
    have hτt : τ ≤ t := ht₀.trans ht
    have hP := lyapunovOp12_eq_integral q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t
    have hint := integrableOn_lyapunov12_integrand h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hω₁ hω₂ ht₀ hadm t ht
    let conj : (H₂ →L[ℝ] H₁) →L[ℝ] (H₂ →L[ℝ] H₁) :=
      (ContinuousLinearMap.compL ℝ H₂ H₁ H₁ (evolutionOp A₁₁ t t₀).adjoint).comp
        ((ContinuousLinearMap.compL ℝ H₂ H₂ H₁).flip (evolutionOp A₂₂ t t₀))
    have hcomm := conj.integral_comp_comm hint
    change ∫ s in Ioi t, conj _ = conj (∫ s in Ioi t, _) at hcomm
    rw [← hP] at hcomm
    change W₁₂ t = conj (P₁₂ t)
    dsimp only [P₁₂]
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : t < s) ↦ ?_
    have hτs : τ ≤ s := hτt.trans hs.le
    dsimp [G₁₂, conj]
    rw [← evolutionOp_comp h₁₁ hτs hτt ht₀, ← evolutionOp_comp h₂₂ hτs hτt ht₀,
      ContinuousLinearMap.adjoint_comp]; rfl
  have hcancel₁ (t : ℝ) (ht : t₀ ≤ t) (v : H₁) :
      evolutionOp A₁₁ t t₀ (evolutionOp A₁₁ t₀ t v) = v :=
    congrArg (fun L : H₁ →L[ℝ] H₁ ↦ L v) (evolutionOp_comp_swap h₁₁ ht₀ (ht₀.trans ht))
  have hcancel₂ (t : ℝ) (ht : t₀ ≤ t) (v : H₂) :
      evolutionOp A₂₂ t t₀ (evolutionOp A₂₂ t₀ t v) = v :=
    congrArg (fun L : H₂ →L[ℝ] H₂ ↦ L v) (evolutionOp_comp_swap h₂₂ ht₀ (ht₀.trans ht))
  have hV_eq (t : ℝ) (ht : t₀ ≤ t) :
      integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t (x t) =
        ⟪z₁ t, W₁₁ t (z₁ t)⟫_ℝ + 2 * ⟪z₁ t, W₁₂ t (z₂ t)⟫_ℝ + ⟪z₂ t, W₂₂ t (z₂ t)⟫_ℝ := by
    rw [integralGainLyapunov_def, lyapunovQuadForm_def, hW₁₁_eq t ht, hW₁₂_eq t ht, hW₂₂_eq t ht]
    dsimp [z₁, z₂, P₁₁, P₁₂, P₂₂]
    simp only [ContinuousLinearMap.adjoint_inner_right, hcancel₁ t ht, hcancel₂ t ht]
  have ⟨hW₁₁_ac, hW₁₁_ae⟩ := setIntegral_Ioi_ac_and_ae_hasDerivAt ha hab hG₁₁_int
  have ⟨hW₂₂_ac, hW₂₂_ae⟩ := setIntegral_Ioi_ac_and_ae_hasDerivAt ha hab hG₂₂_int
  have ⟨hW₁₂_ac, hW₁₂_ae⟩ := setIntegral_Ioi_ac_and_ae_hasDerivAt ha hab hG₁₂_int
  have ⟨hWz₁_ac, hWz₁_ae⟩ := ac_and_ae_hasDerivAt_clm_apply hab hW₁₁_ac hz₁_ac hW₁₁_ae hz₁_ae
  have ⟨hWz₂_ac, hWz₂_ae⟩ := ac_and_ae_hasDerivAt_clm_apply hab hW₂₂_ac hz₂_ac hW₂₂_ae hz₂_ae
  have ⟨hWz₁₂_ac, hWz₁₂_ae⟩ := ac_and_ae_hasDerivAt_clm_apply hab hW₁₂_ac hz₂_ac hW₁₂_ae hz₂_ae
  have ⟨hT₁_ac, hT₁_ae⟩ := ac_and_ae_hasDerivAt_inner hab hz₁_ac hWz₁_ac hz₁_ae hWz₁_ae
  have ⟨hT₂_ac, hT₂_ae⟩ := ac_and_ae_hasDerivAt_inner hab hz₂_ac hWz₂_ac hz₂_ae hWz₂_ae
  have ⟨hT₁₂_ac, hT₁₂_ae⟩ := ac_and_ae_hasDerivAt_inner hab hz₁_ac hWz₁₂_ac hz₁_ae hWz₁₂_ae
  have hRHS_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ ⟪z₁ t, W₁₁ t (z₁ t)⟫_ℝ + 2 * ⟪z₁ t, W₁₂ t (z₂ t)⟫_ℝ + ⟪z₂ t, W₂₂ t (z₂ t)⟫_ℝ)
      a b :=
    (hT₁_ac.add (hT₁₂_ac.const_mul 2)).add hT₂_ac
  refine ⟨hRHS_ac.congr fun t ht ↦ ?_, ?_⟩
  · rw [uIcc_of_le hab] at ht
    exact (hV_eq t (ha.trans ht.1)).symm
  · have hne : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), t ≠ t₀ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
      exact h0.mono fun _ ht _ ↦ ht
    rw [ae_restrict_iff' measurableSet_Icc] at hT₁_ae hT₁₂_ae hT₂_ae hne ⊢
    filter_upwards [hT₁_ae, hT₁₂_ae, hT₂_ae, hne] with t hd₁ hd₁₂ hd₂ ht_ne ht_mem
    have ht_ge : t₀ ≤ t := ha.trans ht_mem.1
    have ht_gt : t₀ < t := lt_of_le_of_ne ht_ge (Ne.symm (ht_ne ht_mem))
    have hsum_d := ((hd₁ ht_mem).add ((hd₁₂ ht_mem).const_mul 2)).add (hd₂ ht_mem)
    have hev : (fun r ↦ integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ r (x r)) =ᶠ[𝓝 t]
        ((fun r ↦ ⟪z₁ r, W₁₁ r (z₁ r)⟫_ℝ) +
          fun y ↦ 2 * ⟪z₁ y, W₁₂ y (z₂ y)⟫_ℝ) +
          fun r ↦ ⟪z₂ r, W₂₂ r (z₂ r)⟫_ℝ := by
      filter_upwards [Ioi_mem_nhds ht_gt] with r (hr : t₀ < r)
      exact hV_eq r hr.le
    refine (hsum_d.congr_of_eventuallyEq hev).congr_deriv ?_
    have hsym₁ := lyapunovOp11_inner_symm h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ hadm hρ ht_ge (x t).fst (A₁₂ t (x t).snd)
    have hsym₂ := lyapunovOp22_inner_symm h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ hadm hρ ht_ge (x t).snd (A₂₁ t (x t).fst)
    have hW₁₁' : (∫ s in Ioi t, G₁₁ s) =
        (evolutionOp A₁₁ t t₀).adjoint ∘L P₁₁ t ∘L evolutionOp A₁₁ t t₀ := hW₁₁_eq t ht_ge
    have hW₂₂' : (∫ s in Ioi t, G₂₂ s) =
        (evolutionOp A₂₂ t t₀).adjoint ∘L P₂₂ t ∘L evolutionOp A₂₂ t t₀ := hW₂₂_eq t ht_ge
    have hW₁₂' : (∫ s in Ioi t, G₁₂ s) =
        (evolutionOp A₁₁ t t₀).adjoint ∘L P₁₂ t ∘L evolutionOp A₂₂ t t₀ := hW₁₂_eq t ht_ge
    rw [hW₁₁', hW₂₂', hW₁₂']
    dsimp [G₁₁, G₂₂, G₁₂, M₁₁, M₂₂, M₁₂, z₁, z₂]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, add_apply, smul_apply,
      one_apply_eq_self, ContinuousLinearMap.adjoint_inner_right, hcancel₁ t ht_ge,
      hcancel₂ t ht_ge, inner_neg_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hc₁ : ⟪A₁₂ t (x t).snd, P₁₁ t (x t).fst⟫_ℝ =
        ⟪(x t).fst, P₁₁ t (A₁₂ t (x t).snd)⟫_ℝ := by
      rw [real_inner_comm]; exact hsym₁.symm
    have hc₂ : ⟪(x t).snd, P₂₂ t (A₂₁ t (x t).fst)⟫_ℝ =
        ⟪A₂₁ t (x t).fst, P₂₂ t (x t).snd⟫_ℝ := by
      rw [hsym₂, real_inner_comm]
    have hc₃ : ⟪P₁₂ t (A₂₁ t (x t).fst), (x t).fst⟫_ℝ =
        ⟪(x t).fst, P₁₂ t (A₂₁ t (x t).fst)⟫_ℝ := real_inner_comm _ _
    have hc₄ : ⟪P₁₂ t (x t).snd, A₁₂ t (x t).snd⟫_ℝ =
        ⟪A₁₂ t (x t).snd, P₁₂ t (x t).snd⟫_ℝ := real_inner_comm _ _
    rw [hc₁, hc₂, hc₃, hc₄]
    ring

include h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- Grönwall exponential decay estimate (`\eqref{Ineq3}`, first display) along any forward Cauchy
trajectory `x(t) = trajFrom (blockOp A₁₁ A₁₂ A₂₁ A₂₂) t₀ x₀`:
`v(t, x(t)) ≤ v(t₀, x₀) exp(-∫_{t₀}^{t} min(q₁(s), q₂(s)) / h(s, t₀) ds)`. -/
theorem integralGainLyapunov_traj_le_exp
    (x₀ : WithLp 2 (H₁ × H₂)) {t : ℝ} (ht : t₀ ≤ t) :
    let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
    let x := trajFrom A t₀ x₀
    let qMin := fun s ↦ min (q₁ s) (q₂ s)
    let h := hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
    integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t (x t) ≤
      integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t₀ x₀ *
        Real.exp (-∫ s in t₀..t, qMin s / h s) := by
  intro A x qMin h
  have hV_ac_ae := integralGainLyapunov_traj_ac_and_ae_hasDerivAt
    h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ x₀ le_rfl ht
  have hh_cont : ContinuousOn h (Ici t₀) :=
    continuousOn_hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁
      ⟨hω₁.1.mono (Ici_subset_Ici.mpr ht₀), fun r hr ↦ hω₁.2 r (ht₀.trans hr)⟩
      ⟨hω₂.1.mono (Ici_subset_Ici.mpr ht₀), fun r hr ↦ hω₂.2 r (ht₀.trans hr)⟩
      (hB₁.2.1.mono fun _ hr ↦ ht₀.trans hr) (hB₂.2.1.mono fun _ hr ↦ ht₀.trans hr)
      (hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t₀ le_rfl)
  have hh_pos : ∀ s : ℝ, t₀ ≤ s → 0 < h s := fun s hs ↦
    hBound_pos (hq₁.1.mono fun _ hr ↦ ht₀.trans hr) (fun r hr ↦ hq₁.2 r (ht₀.trans hr))
      (fun r hr ↦ (hq₂.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ hω₁.2 r (ht₀.trans hr)) (fun r hr ↦ hω₂.2 r (ht₀.trans hr))
      (hB₁.1.mono fun _ hr ↦ ht₀.trans hr) (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).1)
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).2.1)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).2.1.le)
      (hadm.2.2.1 t₀ le_rfl) hadm.2.2.2.2.1 hρ hs
  have hq_cont : ContinuousOn qMin (Icc t₀ t) :=
    (hq₁.1.inf hq₂.1).mono fun _ hr ↦ ht₀.trans hr.1
  have hr_cont : ContinuousOn (fun s ↦ qMin s / h s) (Icc t₀ t) :=
    hq_cont.div (hh_cont.mono fun _ hr ↦ hr.1) fun s hs ↦ (hh_pos s hs.1).ne'
  have hr_iv : IntervalIntegrable (fun s ↦ qMin s / h s) volume t₀ t :=
    hr_cont.intervalIntegrable_of_Icc ht
  let R : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, qMin u / h u
  let E : ℝ → ℝ := fun s ↦ Real.exp (R s)
  have hR_ac : AbsolutelyContinuousOnInterval R t₀ t :=
    hr_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ t :=
    hR_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      HasDerivAt E ((qMin s / h s) * E s) s := by
    have hae := hr_iv.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with s hs_d hs_mem
    have hs_u : s ∈ uIcc t₀ t := by rw [uIcc_of_le ht]; exact hs_mem
    exact ((hs_d hs_u t₀ left_mem_uIcc).exp).congr_deriv (by dsimp [E, R]; ring)
  let V : ℝ → ℝ := fun s ↦ integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ s (x s)
  have hVE_ac : AbsolutelyContinuousOnInterval (fun s ↦ V s * E s) t₀ t := by
    have hV_cont : ContinuousOn V (Icc t₀ t) := by
      have hc := hV_ac_ae.1.continuousOn; rwa [uIcc_of_le ht] at hc
    have hE_cont : ContinuousOn E (Icc t₀ t) := by
      have hc := hE_ac.continuousOn; rwa [uIcc_of_le ht] at hc
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont.norm
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont.norm
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    let C : ℝ := max M₁ 0 + max M₂ 0 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hV_δ⟩ := (absolutelyContinuousOnInterval_iff V t₀ t).mp hV_ac_ae.1
      (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hE_δ⟩ := (absolutelyContinuousOnInterval_iff E t₀ t).mp hE_ac
      (ε / (2 * C)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Fp hFp hsum ↦ ?_⟩
    have hsum1 := hV_δ Fp hFp (hsum.trans_le (min_le_left _ _))
    have hsum2 := hE_δ Fp hFp (hsum.trans_le (min_le_right _ _))
    have hle : ∑ k ∈ Finset.range Fp.1,
          dist (V (Fp.2 k).1 * E (Fp.2 k).1) (V (Fp.2 k).2 * E (Fp.2 k).2) ≤
        C * ∑ k ∈ Finset.range Fp.1, dist (V (Fp.2 k).1) (V (Fp.2 k).2) +
          C * ∑ k ∈ Finset.range Fp.1, dist (E (Fp.2 k).1) (E (Fp.2 k).2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1_mem : (Fp.2 k).1 ∈ Icc t₀ t := by rw [← uIcc_of_le ht]; exact (hFp.1 k hk).1
      have h2_mem : (Fp.2 k).2 ∈ Icc t₀ t := by rw [← uIcc_of_le ht]; exact (hFp.1 k hk).2
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
      have htri : V (Fp.2 k).1 * E (Fp.2 k).1 - V (Fp.2 k).2 * E (Fp.2 k).2 =
          (V (Fp.2 k).1 - V (Fp.2 k).2) * E (Fp.2 k).1 +
            V (Fp.2 k).2 * (E (Fp.2 k).1 - E (Fp.2 k).2) := by ring
      rw [htri]
      have hC1 : |E (Fp.2 k).1| ≤ C := by
        have h' : |E (Fp.2 k).1| ≤ M₂ := by simpa [Real.norm_eq_abs] using hM₂ _ h1_mem
        dsimp [C]; linarith [le_max_left M₂ 0, le_max_right M₁ 0]
      have hC2 : |V (Fp.2 k).2| ≤ C := by
        have h' : |V (Fp.2 k).2| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ _ h2_mem
        dsimp [C]; linarith [le_max_left M₁ 0, le_max_right M₂ 0]
      calc |(V (Fp.2 k).1 - V (Fp.2 k).2) * E (Fp.2 k).1 +
              V (Fp.2 k).2 * (E (Fp.2 k).1 - E (Fp.2 k).2)|
        _ ≤ |(V (Fp.2 k).1 - V (Fp.2 k).2) * E (Fp.2 k).1| +
              |V (Fp.2 k).2 * (E (Fp.2 k).1 - E (Fp.2 k).2)| := abs_add_le _ _
        _ = |V (Fp.2 k).1 - V (Fp.2 k).2| * |E (Fp.2 k).1| +
              |V (Fp.2 k).2| * |E (Fp.2 k).1 - E (Fp.2 k).2| := by rw [abs_mul, abs_mul]
        _ ≤ C * |V (Fp.2 k).1 - V (Fp.2 k).2| + C * |E (Fp.2 k).1 - E (Fp.2 k).2| := by
            exact add_le_add
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hC2 (abs_nonneg _))
    have h1_lt : C * ∑ k ∈ Finset.range Fp.1, dist (V (Fp.2 k).1) (V (Fp.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum1 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    have h2_lt : C * ∑ k ∈ Finset.range Fp.1, dist (E (Fp.2 k).1) (E (Fp.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum2 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  have hVE_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      HasDerivAt (fun r ↦ V r * E r)
        ((-q₁ s * ‖(x s).fst‖ ^ 2 - q₂ s * ‖(x s).snd‖ ^ 2 + (qMin s / h s) * V s) * E s) s := by
    filter_upwards [hV_ac_ae.2, hE_ae] with s hVs hEs
    exact (hVs.mul hEs).congr_deriv (by ring)
  have hnonpos : ∀ᵐ s ∂volume.restrict (Ioc t₀ t), deriv (fun r ↦ V r * E r) s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Icc] at hVE_ae
    filter_upwards [hVE_ae] with s hs hs_u
    have hs_mem := Ioc_subset_Icc_self hs_u
    rw [(hs hs_mem).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hq_nn : 0 ≤ qMin s := le_min (hq₁.2 s (ht₀.trans hs_mem.1)).le
      (hq₂.2 s (ht₀.trans hs_mem.1)).le
    have hh_p : 0 < h s := hh_pos s hs_mem.1
    have hVs_le : V s ≤ h s * ‖x s‖ ^ 2 :=
      integralGainLyapunov_le h₁₁ h₁₂ h₂₁ h₂₂ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ hs_mem.1 (x s)
    have hqV : (qMin s / h s) * V s ≤ qMin s * ‖x s‖ ^ 2 := by
      calc (qMin s / h s) * V s
        _ ≤ (qMin s / h s) * (h s * ‖x s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hVs_le (div_nonneg hq_nn hh_p.le)
        _ = qMin s * ‖x s‖ ^ 2 := by field_simp [hh_p.ne']
    have hq_quad : qMin s * ‖x s‖ ^ 2 ≤ q₁ s * ‖(x s).fst‖ ^ 2 + q₂ s * ‖(x s).snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      calc qMin s * (‖(x s).fst‖ ^ 2 + ‖(x s).snd‖ ^ 2)
        _ = qMin s * ‖(x s).fst‖ ^ 2 + qMin s * ‖(x s).snd‖ ^ 2 := by ring
        _ ≤ q₁ s * ‖(x s).fst‖ ^ 2 + q₂ s * ‖(x s).snd‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    linarith
  have hsub_nonpos : V t * E t - V t₀ * E t₀ ≤ 0 := by
    rw [← hVE_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht]
    exact MeasureTheory.integral_nonpos_of_ae hnonpos
  have hEt₀ : E t₀ = 1 := by simp [E, R]
  have hx_at : x t₀ = x₀ := trajFrom_self A t₀ x₀
  have hVt_le : V t * E t ≤ V t₀ := by rw [hEt₀, mul_one] at hsub_nonpos; linarith
  have hexp_inv : (E t)⁻¹ = Real.exp (-∫ s in t₀..t, qMin s / h s) := by
    dsimp [E, R]; rw [← Real.exp_neg]
  calc V t = (V t * E t) * (E t)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ ≤ V t₀ * (E t)⁻¹ := mul_le_mul_of_nonneg_right hVt_le (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = V t₀ * Real.exp (-∫ s in t₀..t, qMin s / h s) := by rw [hexp_inv]
    _ = integralGainLyapunov q₁ q₂ ω₁ ω₂ A₁₁ A₁₂ A₂₁ A₂₂ t₀ t₀ x₀ *
          Real.exp (-∫ s in t₀..t, qMin s / h s) := by simp [V, hx_at]

end LyapunovTrajectory

end TrajectoryDissipation

/-! ### 3. Theorem 1 Solution Estimate -/

section MainResults

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {τ t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
  (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
  (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂) (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁)
  (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
  (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
  (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
  (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- Cone-trajectory norm bound (`\eqref{Ineq3}`, second display): for initial state
`x₀ ∈ K₁.prodLp K₂` and any `t ≥ t₀`,
`‖x(t; t₀, x₀)‖ ≤ √(h(t₀, t₀) / φ(t)) exp(-∫_{t₀}^{t} q(s) / (2 h(s, t₀)) ds) ‖x₀‖`. -/
theorem norm_trajFrom_cone_le {x₀ : WithLp 2 (H₁ × H₂)} (hx₀ : x₀ ∈ K₁.prodLp K₂)
    {t : ℝ} (ht : t₀ ≤ t) :
    let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
    let qMin := fun s ↦ min (q₁ s) (q₂ s)
    let phiMin := fun s ↦ min (phiWeight q₁ γ₁ δ₁ s) (phiWeight q₂ γ₂ δ₂ s)
    let h := hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
    ‖trajFrom A t₀ x₀ t‖ ≤
      Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖x₀‖ := by
  intro A qMin phiMin h
  have hφ_pos : 0 < phiMin t := lt_min
    (phiWeight_pos_of_admissible hq₁ hB₁ (ht₀.trans ht) (hadm.1 t ht))
    (phiWeight_pos_of_admissible hq₂ hB₂ (ht₀.trans ht) (hadm.2.1 t ht))
  have hW_block : IsWazewskiSystem τ A (K₁.prodLp K₂) :=
    isWazewskiSystem_blockOp_of_decoupled_and_offDiag hW₁.isGenerating hW₁.isSelfDual
      hW₂.isGenerating hW₂.isSelfDual hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
      (fun r s hs hsr ↦ hW₁.evolutionOp_pos hs hsr)
      (fun r s hs hsr ↦ hW₂.evolutionOp_pos hs hsr) hpos₁₂ hpos₂₁
  have hx_cone : trajFrom A t₀ x₀ t ∈ K₁.prodLp K₂ :=
    hW_block.evolutionOp_pos ht₀ ht x₀ hx₀
  have hlow := integralGainLyapunov_ge h₁₂ h₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ
    hW₁ hW₂ hpos₁₂ hpos₂₁ ht hx_cone
  have hdecay := integralGainLyapunov_traj_le_exp hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ x₀ ht
  have hup₀ := integralGainLyapunov_le hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
    hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ le_rfl x₀
  have hchain : phiMin t * ‖trajFrom A t₀ x₀ t‖ ^ 2 ≤
      h t₀ * ‖x₀‖ ^ 2 * Real.exp (-∫ s in t₀..t, qMin s / h s) :=
    hlow.trans (hdecay.trans (mul_le_mul_of_nonneg_right hup₀ (Real.exp_pos _).le))
  have hh₀_nn : 0 ≤ h t₀ :=
    hBound_nonneg (fun r hr ↦ (hq₁.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ (hq₂.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ hω₁.2 r (ht₀.trans hr)) (fun r hr ↦ hω₂.2 r (ht₀.trans hr))
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).2.1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).2.1.le) hρ le_rfl
  have hdiv : ‖trajFrom A t₀ x₀ t‖ ^ 2 ≤
      (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / h s) * ‖x₀‖ ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hchain hφ_pos.le
    rw [mul_comm (phiMin t), mul_div_cancel_right₀ _ hφ_pos.ne'] at h1
    refine h1.trans_eq ?_; ring
  have hexp_half : Real.exp (-∫ s in t₀..t, qMin s / h s) =
      (Real.exp (-∫ s in t₀..t, qMin s / (2 * h s))) ^ 2 := by
    have h2 : (-∫ s in t₀..t, qMin s / (2 * h s)) + (-∫ s in t₀..t, qMin s / (2 * h s)) =
        -∫ s in t₀..t, qMin s / h s := by
      have hhalf : (fun s ↦ qMin s / (2 * h s)) = fun s ↦ (2⁻¹ : ℝ) * (qMin s / h s) := by
        ext s; ring
      rw [hhalf, intervalIntegral.integral_const_mul]; ring
    rw [sq, ← Real.exp_add, h2]
  have hsq_rhs : (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / h s) * ‖x₀‖ ^ 2 =
      (Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖x₀‖) ^ 2 := by
    rw [hexp_half, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hh₀_nn hφ_pos.le)]
  rw [hsq_rhs] at hdiv
  have hrhs_nn : 0 ≤ Real.sqrt (h t₀ / phiMin t) *
      Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖x₀‖ := by positivity
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hrhs_nn))

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- **Theorem 1, Quantitative Whole-Space Solution Bound (`\label{th:main-result}`,
`\eqref{estimate-for-solutions}`)**: for any nonflatness constant `aK` of `K₁.prodLp K₂`
(which exists automatically for every generating proper cone in complete `WithLp 2 (H₁ × H₂)`
and equals `1` for self-dual cones), any initial state `x₀ : WithLp 2 (H₁ × H₂)`, and any
`t ≥ t₀`,
`‖x(t; t₀, x₀)‖ ≤ 2 a_K √(h(t₀, t₀) / φ(t)) exp(-∫_{t₀}^{t} q(s) / (2 h(s, t₀)) ds) ‖x₀‖`. -/
theorem mainTheorem_estimate {aK : ℝ} (haK : IsNonflatCone (K₁.prodLp K₂) aK)
    (x₀ : WithLp 2 (H₁ × H₂)) {t : ℝ} (ht : t₀ ≤ t) :
    let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
    let qMin := fun s ↦ min (q₁ s) (q₂ s)
    let phiMin := fun s ↦ min (phiWeight q₁ γ₁ δ₁ s) (phiWeight q₂ γ₂ δ₂ s)
    let h := hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
    ‖trajFrom A t₀ x₀ t‖ ≤
      2 * aK * Real.sqrt (h t₀ / phiMin t) *
        Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖x₀‖ := by
  intro A qMin phiMin h
  obtain ⟨_, hdecomp⟩ := haK
  obtain ⟨xPos, hxPos, xNeg, hxNeg, hx_eq, hxPos_le, hxNeg_le⟩ := hdecomp x₀
  have hlin : trajFrom A t₀ x₀ t = trajFrom A t₀ xPos t - trajFrom A t₀ xNeg t := by
    rw [trajFrom_apply, trajFrom_apply, trajFrom_apply, hx_eq, map_sub]
  have hp := norm_trajFrom_cone_le hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ hxPos ht
  have hn := norm_trajFrom_cone_le hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ hxNeg ht
  have hfac_nn : 0 ≤ Real.sqrt (h t₀ / phiMin t) *
      Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) := by positivity
  calc ‖trajFrom A t₀ x₀ t‖
    _ = ‖trajFrom A t₀ xPos t - trajFrom A t₀ xNeg t‖ := by rw [hlin]
    _ ≤ ‖trajFrom A t₀ xPos t‖ + ‖trajFrom A t₀ xNeg t‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖xPos‖ +
          Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖xNeg‖ :=
        add_le_add hp hn
    _ ≤ Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) *
          (aK * ‖x₀‖) +
        Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) *
          (aK * ‖x₀‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hxPos_le hfac_nn)
          (mul_le_mul_of_nonneg_left hxNeg_le hfac_nn)
    _ = 2 * aK * Real.sqrt (h t₀ / phiMin t) *
          Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖x₀‖ := by ring

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- **Theorem 1, Self-Dual Cone Specialization (`aK = 1`)**: using Moreau's orthogonal cone
decomposition (`isNonflatCone_one_of_isSelfDual`), any self-dual Wazewski cones `K₁, K₂` give
nonflatness constant `1`, yielding the explicit factor `2` in `\eqref{estimate-for-solutions}`. -/
theorem mainTheorem_estimate_selfadjoint (x₀ : WithLp 2 (H₁ × H₂)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖trajFrom (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) t₀ x₀ t‖ ≤
      2 * Real.sqrt
          (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ /
            min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) *
        Real.exp
          (-∫ s in t₀..t,
            min (q₁ s) (q₂ s) / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) *
        ‖x₀‖ := by
  have haK : IsNonflatCone (K₁.prodLp K₂) 1 :=
    isNonflatCone_one_of_isSelfDual
      (ProperCone.isSelfDual_prodLp_iff.mpr ⟨hW₁.isSelfDual, hW₂.isSelfDual⟩)
  simpa using mainTheorem_estimate hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ haK x₀ ht

end MainResults

end Papers.arxiv_2503_09471

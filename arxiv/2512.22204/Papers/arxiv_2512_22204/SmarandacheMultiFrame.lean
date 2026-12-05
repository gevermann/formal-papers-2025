module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Bilal Tekyoldaş, "Smarandache
   curves and their properties on null curves in lightlike cone space $\mathbb{Q}_{2}^{3}$",
   arXiv:2512.22204 (v2), https://arxiv.org/abs/2512.22204. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22204.OrthogonalNull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three- and Four-Frame Smarandache Curves ($\gamma_{\gamma\xi W}$ and $\gamma_{\gamma\xi NW}$)

Formalizes Definitions 7–8 and Equations (3.62)–(3.79) for the $\gamma_{\gamma\xi W}$- and
$\gamma_{\gamma\xi NW}$-Smarandache curves in Section 3 of Fatma Almaz and Bilal Tekyoldaş,
*Smarandache curves and their properties on null curves in lightlike cone space
$\mathbb{Q}_{2}^{3}$* (`arXiv:2512.22204v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Curve 6 ($\gamma_{\gamma\xi W}$, Def. 7, Eqs. (3.62)–(3.71)): `coeffsGXiW`, `speedRadicandGXiW`,
  `speedFactorGXiW`, `tangentCoeffsGXiW`, `accelCoeffsGXiW`, `deriv_unitTangentGXiW`,
  `wronskianGXiW`, `gamma14PerpGXiW`, `transversalNGXiW`, `transversalWGXiW`,
  `deriv_transversalNGXiW` (restoring $(\gamma_3')^2$ in $M_6$, factor $1/4$ in $\Omega_6$, and the
  exact sign of $\langle \gamma_{14}^\perp, \gamma' \rangle$).
- Curve 7 ($\gamma_{\gamma\xi NW}$, Def. 8, Eqs. (3.72)–(3.79)): `rawTangentCoeffsGXiNW`,
  `speedRadicandGXiNW`, `speedFactorGXiNW`, `tangentCoeffsGXiNW`, `accelCoeffsGXiNW`,
  `deriv_unitTangentGXiNW`, `wronskianGXiNW`, `gamma14PerpGXiNW`, `transversalNGXiNW`,
  `transversalWGXiNW`, `deriv_transversalNGXiNW` (with $+\kappa_2\cosh\omega_2$ in $\alpha_1^7$,
  $b_3^7 \kappa_2$ in $c_1^7$, and exact sign of $\langle \gamma_{14}^\perp, \gamma' \rangle$).
-/

public section

open scoped Topology

namespace Papers.arxiv_2512_22204

private lemma transversalNOfParam_eq (f g : ℝ → ℝ) (m t : ℝ) : transversalNOfParam f g m t =
    (PseudoEuclidean.e42Inner (orthoNull14 (coneCurveConstM f g m t))
      (deriv (coneCurveConstM f g m) t))⁻¹ • orthoNull14 (coneCurveConstM f g m t) :=
  PseudoEuclidean.transversalNOfParam_def f g m t

private lemma transversalWOfParam_eq (f g : ℝ → ℝ) (m t : ℝ) : transversalWOfParam f g m t =
    -(PseudoEuclidean.e42Inner (orthoNull14 (coneCurveConstM f g m t))
      (deriv (coneCurveConstM f g m) t))⁻¹ •
        deriv (fun s => orthoNull14 (coneCurveConstM f g m s)) t :=
  PseudoEuclidean.transversalWOfParam_def f g m t

private lemma diff_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (coneCurveConstM f g m) t := by
  rw [show coneCurveConstM f g m = fun s => ![f s + m * g s, g s - m * f s, f s - m * g s,
    g s + m * f s] from funext fun s => (PseudoEuclidean.coneCurveConstM_def f g m s).trans
      (PseudoEuclidean.coneCurveParam_def f g (fun _ => m) s)]
  refine differentiableAt_pi.mpr fun i => ?_; fin_cases i <;> first
    | exact hf.fun_add (hg.const_mul m) | exact hg.fun_sub (hf.const_mul m)
    | exact hf.fun_sub (hg.const_mul m) | exact hg.fun_add (hf.const_mul m)

private lemma diff_orthoNull14_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ∀ i : Fin 4, DifferentiableAt ℝ (fun s => orthoNull14 (coneCurveConstM f g m s) i) t := by
  have heq := orthoNull14_coneCurveConstM f g m
  intro i; simp_rw [heq]; fin_cases i <;> first
    | exact hg.fun_sub (hf.const_mul m) | exact hf.fun_neg.fun_sub (hg.const_mul m)
    | exact hg.fun_neg.fun_sub (hf.const_mul m) | exact hf.fun_sub (hg.const_mul m)

/-! ### 6. The $\gamma_{\gamma\xi W}$-Smarandache Curve (Definition 7, Eqs. (3.62)–(3.71)) -/

/-- Coordinate functions $(\gamma_1, \gamma_2, \gamma_3)$ for $\gamma_{\gamma\xi W}$ (3.63). -/
noncomputable def coeffsGXiW (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh (ω₁ t) * Real.sin (ω₂ t), Real.sinh (ω₁ t) * Real.cos (ω₂ t), Real.cosh (ω₁ t)]

theorem coeffsGXiW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : coeffsGXiW ω₁ ω₂ t =
    ![Real.sinh (ω₁ t) * Real.sin (ω₂ t), Real.sinh (ω₁ t) * Real.cos (ω₂ t),
      Real.cosh (ω₁ t)] := by rfl

private lemma coeffsGXiW_hasDeriv {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    HasDerivAt (fun s => coeffsGXiW ω₁ ω₂ s 0) (Real.cosh (ω₁ t) * deriv ω₁ t * Real.sin (ω₂ t) +
      Real.sinh (ω₁ t) * (Real.cos (ω₂ t) * deriv ω₂ t)) t ∧
    HasDerivAt (fun s => coeffsGXiW ω₁ ω₂ s 1) (Real.cosh (ω₁ t) * deriv ω₁ t * Real.cos (ω₂ t) +
      Real.sinh (ω₁ t) * (-Real.sin (ω₂ t) * deriv ω₂ t)) t ∧
    HasDerivAt (fun s => coeffsGXiW ω₁ ω₂ s 2) (Real.sinh (ω₁ t) * deriv ω₁ t) t :=
  ⟨((Real.hasDerivAt_sinh (ω₁ t)).comp t hω₁.hasDerivAt).mul
      ((Real.hasDerivAt_sin (ω₂ t)).comp t hω₂.hasDerivAt),
    ((Real.hasDerivAt_sinh (ω₁ t)).comp t hω₁.hasDerivAt).mul
      ((Real.hasDerivAt_cos (ω₂ t)).comp t hω₂.hasDerivAt),
    (Real.hasDerivAt_cosh (ω₁ t)).comp t hω₁.hasDerivAt⟩

/-- Exact $E_2^4$ norm of $\gamma_{\gamma\xi W}(t)$: equals
$\sinh(2\omega_1(t))\sin\omega_2(t)$. -/
theorem innerE24_smarandacheGXiW_self (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheGXiW F ω₁ ω₂ t) (smarandacheGXiW F ω₁ ω₂ t) =
      Real.sinh (2 * ω₁ t) * Real.sin (ω₂ t) := by
  rw [smarandacheGXiW_eq_frameCombo, innerE24_frameCombo_self, Real.sinh_two_mul]; ring

/-- $\gamma_{\gamma\xi W}(t) \in \mathbb{Q}_2^3$ iff $\omega_1(t) = 0$ or $\sin\omega_2(t) = 0$. -/
theorem isNullVec_smarandacheGXiW_iff (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    IsNullVec (smarandacheGXiW F ω₁ ω₂ t) ↔ ω₁ t = 0 ∨ Real.sin (ω₂ t) = 0 := by
  rw [isNullVec_iff, innerE24_smarandacheGXiW_self, mul_eq_zero, Real.sinh_eq_zero]; simp

/-- Equation (3.63): derivative of $\gamma_{\gamma\xi W}$ in the natural Frenet frame. -/
theorem deriv_smarandacheGXiW (F : NaturalFrenetFrame) {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0; let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1
    let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2
    deriv (smarandacheGXiW F ω₁ ω₂) t = F.frameCombo t (deriv γ₁ t + γ₂ t * F.κ₁ t)
      (γ₁ t + deriv γ₂ t + F.h t * γ₂ t - F.κ₂ t * γ₃ t) (-F.κ₁ t * γ₃ t) (deriv γ₃ t) := by
  obtain ⟨hc0, hc1, hc2⟩ := coeffsGXiW_hasDeriv hω₁ hω₂
  have heq : smarandacheGXiW F ω₁ ω₂ = fun s =>
      F.frameCombo s (coeffsGXiW ω₁ ω₂ s 0) (coeffsGXiW ω₁ ω₂ s 1) 0 (coeffsGXiW ω₁ ω₂ s 2) :=
    funext fun s => smarandacheGXiW_eq_frameCombo F ω₁ ω₂ s
  rw [heq, F.deriv_frameCombo hc0.differentiableAt hc1.differentiableAt
    (differentiableAt_const 0) hc2.differentiableAt, deriv_const']; congr 1 <;> ring

/-- Exact $E_2^4$ squared velocity norm $\langle \gamma_{\gamma\xi W}',
\gamma_{\gamma\xi W}' \rangle$. -/
theorem innerE24_deriv_smarandacheGXiW_self (F : NaturalFrenetFrame) {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0; let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1
    let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2
    innerE24 (deriv (smarandacheGXiW F ω₁ ω₂) t) (deriv (smarandacheGXiW F ω₁ ω₂) t) =
      2 * ((deriv γ₁ t + γ₂ t * F.κ₁ t) * deriv γ₃ t +
        (γ₁ t + deriv γ₂ t + F.h t * γ₂ t - F.κ₂ t * γ₃ t) * (-F.κ₁ t * γ₃ t)) := by
  rw [deriv_smarandacheGXiW F hω₁ hω₂, innerE24_frameCombo_self]

/-- Radicand of $M_6$ (Equation (3.64) with $(\gamma_3')^2$ restored). -/
noncomputable def speedRadicandGXiW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0; let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1
  let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2
  (-(deriv γ₁ t + γ₂ t * F.κ₁ t) ^ 2) - (γ₁ t + deriv γ₂ t + F.h t * γ₂ t - F.κ₂ t * γ₃ t) ^ 2 +
    (-F.κ₁ t * γ₃ t) ^ 2 + (deriv γ₃ t) ^ 2

theorem speedRadicandGXiW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    speedRadicandGXiW F ω₁ ω₂ t = let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0
      let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1; let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2
      (-(deriv γ₁ t + γ₂ t * F.κ₁ t) ^ 2) - (γ₁ t + deriv γ₂ t + F.h t * γ₂ t -
        F.κ₂ t * γ₃ t) ^ 2 + (-F.κ₁ t * γ₃ t) ^ 2 + (deriv γ₃ t) ^ 2 := by rfl

/-- Equation (3.64): speed factor $M_6$ for $\gamma_{\gamma\xi W}$ (with $(\gamma_3')^2$). -/
noncomputable def speedFactorGXiW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandGXiW F ω₁ ω₂ t)

theorem speedFactorGXiW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    speedFactorGXiW F ω₁ ω₂ t = Real.sqrt (speedRadicandGXiW F ω₁ ω₂ t) := by rfl

/-- Algebraic match between `frameCoordNormSq` of the Equation (3.63) coefficients and $M_6^2$. -/
theorem frameCoordNormSq_GXiW_eq (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0; let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1
    let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2
    frameCoordNormSq (deriv γ₁ t + γ₂ t * F.κ₁ t)
        (γ₁ t + deriv γ₂ t + F.h t * γ₂ t - F.κ₂ t * γ₃ t) (-F.κ₁ t * γ₃ t) (deriv γ₃ t) =
      speedRadicandGXiW F ω₁ ω₂ t := by simp only [frameCoordNormSq_apply, speedRadicandGXiW_def]

/-- Normalized tangent coefficients $(\alpha_1^6, \alpha_2^6, \alpha_3^6, \alpha_4^6)$ (3.65). -/
noncomputable def tangentCoeffsGXiW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0; let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1
  let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2; let M := speedFactorGXiW F ω₁ ω₂ t
  ![(deriv γ₁ t + γ₂ t * F.κ₁ t) / M, (γ₁ t + deriv γ₂ t + F.h t * γ₂ t - F.κ₂ t * γ₃ t) / M,
    -F.κ₁ t * γ₃ t / M, deriv γ₃ t / M]

theorem tangentCoeffsGXiW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    tangentCoeffsGXiW F ω₁ ω₂ t = let γ₁ := fun s => coeffsGXiW ω₁ ω₂ s 0
      let γ₂ := fun s => coeffsGXiW ω₁ ω₂ s 1; let γ₃ := fun s => coeffsGXiW ω₁ ω₂ s 2
      let M := speedFactorGXiW F ω₁ ω₂ t
      ![(deriv γ₁ t + γ₂ t * F.κ₁ t) / M, (γ₁ t + deriv γ₂ t + F.h t * γ₂ t -
        F.κ₂ t * γ₃ t) / M, -F.κ₁ t * γ₃ t / M, deriv γ₃ t / M] := by rfl

/-- Second-derivative frame coefficients $(b_1^6, b_2^6, b_3^6, b_4^6)$ in Equation (3.66). -/
noncomputable def accelCoeffsGXiW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  let α := fun s => tangentCoeffsGXiW F ω₁ ω₂ s; let M := speedFactorGXiW F ω₁ ω₂ t
  ![(deriv (fun s => α s 0) t + α t 1 * F.κ₁ t + α t 2 * F.κ₂ t) / M,
    (deriv (fun s => α s 1) t + α t 0 + α t 1 * F.h t - α t 3 * F.κ₂ t) / M,
    (deriv (fun s => α s 2) t - α t 2 * F.h t - α t 3 * F.κ₁ t) / M,
    (-α t 2 + deriv (fun s => α s 3) t) / M]

theorem accelCoeffsGXiW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    accelCoeffsGXiW F ω₁ ω₂ t =
      let α := fun s => tangentCoeffsGXiW F ω₁ ω₂ s; let M := speedFactorGXiW F ω₁ ω₂ t
      ![(deriv (fun s => α s 0) t + α t 1 * F.κ₁ t + α t 2 * F.κ₂ t) / M,
        (deriv (fun s => α s 1) t + α t 0 + α t 1 * F.h t - α t 3 * F.κ₂ t) / M,
        (deriv (fun s => α s 2) t - α t 2 * F.h t - α t 3 * F.κ₁ t) / M,
        (-α t 2 + deriv (fun s => α s 3) t) / M] := by rfl

/-- Equation (3.66): derivative of $\xi_{\gamma_{\gamma\xi W}}$ scaled by $1/M_6$. -/
theorem deriv_unitTangentGXiW (F : NaturalFrenetFrame) {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ω₁ s) (hdω₁ : DifferentiableAt ℝ (deriv ω₁) t)
    (hω₂ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ω₂ s) (hdω₂ : DifferentiableAt ℝ (deriv ω₂) t)
    (hh : DifferentiableAt ℝ F.h t) (hk1 : DifferentiableAt ℝ F.κ₁ t)
    (hk2 : DifferentiableAt ℝ F.κ₂ t) (hpos : 0 < speedRadicandGXiW F ω₁ ω₂ t) :
    (speedFactorGXiW F ω₁ ω₂ t)⁻¹ • deriv (fun s => F.frameCombo s
        (tangentCoeffsGXiW F ω₁ ω₂ s 0) (tangentCoeffsGXiW F ω₁ ω₂ s 1)
        (tangentCoeffsGXiW F ω₁ ω₂ s 2) (tangentCoeffsGXiW F ω₁ ω₂ s 3)) t =
      F.frameCombo t (accelCoeffsGXiW F ω₁ ω₂ t 0) (accelCoeffsGXiW F ω₁ ω₂ t 1)
        (accelCoeffsGXiW F ω₁ ω₂ t 2) (accelCoeffsGXiW F ω₁ ω₂ t 3) := by
  have hd_ev : ∀ᶠ s in 𝓝 t,
      deriv (fun r => coeffsGXiW ω₁ ω₂ r 0) s = Real.cosh (ω₁ s) * deriv ω₁ s * Real.sin (ω₂ s) +
        Real.sinh (ω₁ s) * (Real.cos (ω₂ s) * deriv ω₂ s) ∧
      deriv (fun r => coeffsGXiW ω₁ ω₂ r 1) s = Real.cosh (ω₁ s) * deriv ω₁ s * Real.cos (ω₂ s) +
        Real.sinh (ω₁ s) * (-Real.sin (ω₂ s) * deriv ω₂ s) ∧
      deriv (fun r => coeffsGXiW ω₁ ω₂ r 2) s = Real.sinh (ω₁ s) * deriv ω₁ s := by
    filter_upwards [hω₁, hω₂] with s hs1 hs2
    obtain ⟨d0, d1, d2⟩ := coeffsGXiW_hasDeriv hs1 hs2; exact ⟨d0.deriv, d1.deriv, d2.deriv⟩
  have hsh := Real.differentiable_sinh.differentiableAt.comp t hω₁.self_of_nhds
  have hch := Real.differentiable_cosh.differentiableAt.comp t hω₁.self_of_nhds
  have hsn := Real.differentiable_sin.differentiableAt.comp t hω₂.self_of_nhds
  have hcs := Real.differentiable_cos.differentiableAt.comp t hω₂.self_of_nhds
  have hc0 := hsh.fun_mul hsn; have hc1 := hsh.fun_mul hcs; have hc2 := hch
  have hdc0 : DifferentiableAt ℝ (fun s => deriv (fun r => coeffsGXiW ω₁ ω₂ r 0) s) t :=
    (((hch.fun_mul hdω₁).fun_mul hsn).fun_add
      (hsh.fun_mul (hcs.fun_mul hdω₂))).congr_of_eventuallyEq (hd_ev.mono fun _ h => h.1)
  have hdc1 : DifferentiableAt ℝ (fun s => deriv (fun r => coeffsGXiW ω₁ ω₂ r 1) s) t :=
    (((hch.fun_mul hdω₁).fun_mul hcs).fun_add (hsh.fun_mul
      (hsn.fun_neg.fun_mul hdω₂))).congr_of_eventuallyEq (hd_ev.mono fun _ h => h.2.1)
  have hdc2 : DifferentiableAt ℝ (fun s => deriv (fun r => coeffsGXiW ω₁ ω₂ r 2) s) t :=
    (hsh.fun_mul hdω₁).congr_of_eventuallyEq (hd_ev.mono fun _ h => h.2.2)
  have hn0 : DifferentiableAt ℝ (fun s =>
      deriv (fun r => coeffsGXiW ω₁ ω₂ r 0) s + coeffsGXiW ω₁ ω₂ s 1 * F.κ₁ s) t :=
    hdc0.fun_add (hc1.fun_mul hk1)
  have hn1 : DifferentiableAt ℝ (fun s => coeffsGXiW ω₁ ω₂ s 0 +
      deriv (fun r => coeffsGXiW ω₁ ω₂ r 1) s + F.h s * coeffsGXiW ω₁ ω₂ s 1 -
        F.κ₂ s * coeffsGXiW ω₁ ω₂ s 2) t :=
    ((hc0.fun_add hdc1).fun_add (hh.fun_mul hc1)).fun_sub (hk2.fun_mul hc2)
  have hn2 : DifferentiableAt ℝ (fun s => -F.κ₁ s * coeffsGXiW ω₁ ω₂ s 2) t :=
    hk1.fun_neg.fun_mul hc2
  have hrad : DifferentiableAt ℝ (speedRadicandGXiW F ω₁ ω₂) t :=
    (((hn0.fun_pow 2).fun_neg.fun_sub (hn1.fun_pow 2)).fun_add
      (hn2.fun_pow 2)).fun_add (hdc2.fun_pow 2)
  have hM : DifferentiableAt ℝ (speedFactorGXiW F ω₁ ω₂) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorGXiW F ω₁ ω₂ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have ht : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => tangentCoeffsGXiW F ω₁ ω₂ s i) t :=
    fun i => by fin_cases i <;>
      [exact hn0.fun_div hM hM0; exact hn1.fun_div hM hM0;
       exact hn2.fun_div hM hM0; exact hdc2.fun_div hM hM0]
  rw [F.deriv_frameCombo (ht 0) (ht 1) (ht 2) (ht 3)]
  ext i; simp only [accelCoeffsGXiW_def,
    PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Cone coordinate parameter $f_6$ for $\gamma_{\gamma\xi W}$ (Equation (3.67)). -/
noncomputable def paramFGXiW (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sinh (ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) / 2

theorem paramFGXiW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    paramFGXiW ω₁ ω₂ t = Real.sinh (ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) / 2 := by rfl

/-- Cone coordinate parameter $g_6$ for $\gamma_{\gamma\xi W}$ (Equation (3.67)). -/
noncomputable def paramGGXiW (ω₁ _ω₂ : ℝ → ℝ) (t : ℝ) : ℝ := Real.cosh (ω₁ t) / 2

theorem paramGGXiW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    paramGGXiW ω₁ ω₂ t = Real.cosh (ω₁ t) / 2 := by rfl

/-- Equation (3.67): Wronskian $\Omega_6$ for $\gamma_{\gamma\xi W}$ (with exact factor $1/4$). -/
noncomputable def wronskianGXiW (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 4) * (-deriv ω₁ t * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) -
    (1 / 2) * deriv ω₂ t * (Real.cos (ω₂ t) - Real.sin (ω₂ t)) * Real.sinh (2 * ω₁ t))

theorem wronskianGXiW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : wronskianGXiW ω₁ ω₂ t =
    (1 / 4) * (-deriv ω₁ t * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) -
      (1 / 2) * deriv ω₂ t * (Real.cos (ω₂ t) - Real.sin (ω₂ t)) * Real.sinh (2 * ω₁ t)) := by rfl

/-- Proof of Equation (3.67): $f_6 g_6' - f_6' g_6 = \Omega_6$. -/
theorem wronskianGXiW_eq {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    paramFGXiW ω₁ ω₂ t * deriv (paramGGXiW ω₁ ω₂) t -
      deriv (paramFGXiW ω₁ ω₂) t * paramGGXiW ω₁ ω₂ t = wronskianGXiW ω₁ ω₂ t := by
  have df : HasDerivAt (paramFGXiW ω₁ ω₂)
      (((Real.cosh (ω₁ t) * deriv ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) +
        Real.sinh (ω₁ t) * (Real.cos (ω₂ t) * deriv ω₂ t + -Real.sin (ω₂ t) * deriv ω₂ t)) / 2)
      t := (((Real.hasDerivAt_sinh (ω₁ t)).comp t hω₁.hasDerivAt).mul
        (((Real.hasDerivAt_sin (ω₂ t)).comp t hω₂.hasDerivAt).add
          ((Real.hasDerivAt_cos (ω₂ t)).comp t hω₂.hasDerivAt))).div_const 2
  have dg : HasDerivAt (paramGGXiW ω₁ ω₂) (Real.sinh (ω₁ t) * deriv ω₁ t / 2) t :=
    ((Real.hasDerivAt_cosh (ω₁ t)).comp t hω₁.hasDerivAt).div_const 2
  rw [df.deriv, dg.deriv]
  have hch_sq := Real.cosh_sq_sub_sinh_sq (ω₁ t)
  simp only [paramFGXiW_def, paramGGXiW_def, wronskianGXiW_def, Real.sinh_two_mul]
  linear_combination -(1 / 4) * deriv ω₁ t * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) * hch_sq

/-- Orthogonal null field $\gamma_{14}^\perp$ for $\gamma_{\gamma\xi W}$ (Equation (3.68)). -/
noncomputable def gamma14PerpGXiW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  orthoNull14 (coneCurveConstM (paramFGXiW ω₁ ω₂) (paramGGXiW ω₁ ω₂) m t)

theorem gamma14PerpGXiW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : gamma14PerpGXiW ω₁ ω₂ m t =
    orthoNull14 (coneCurveConstM (paramFGXiW ω₁ ω₂) (paramGGXiW ω₁ ω₂) m t) := by rfl

/-- Explicit coordinate formula $(c_1^6, c_2^6, c_3^6, c_4^6)$ matching Equation (3.68). -/
theorem gamma14PerpGXiW_eq_explicit (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) :
    gamma14PerpGXiW ω₁ ω₂ m t =
      ![(Real.cosh (ω₁ t) - m * Real.sinh (ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t))) / 2,
        (-Real.sinh (ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) - m * Real.cosh (ω₁ t)) / 2,
        (-Real.cosh (ω₁ t) - m * Real.sinh (ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t))) / 2,
        (Real.sinh (ω₁ t) * (Real.sin (ω₂ t) + Real.cos (ω₂ t)) - m * Real.cosh (ω₁ t)) / 2] := by
  rw [gamma14PerpGXiW_def, orthoNull14_coneCurveConstM]
  ext i; fin_cases i <;> simp [paramFGXiW_def, paramGGXiW_def] <;> ring

/-- Equation (3.70): transversal vector field $N_{\gamma\xi W}$ (with $\Omega_6$). -/
noncomputable def transversalNGXiW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (1 / (2 * (1 + m ^ 2) * wronskianGXiW ω₁ ω₂ t)) • gamma14PerpGXiW ω₁ ω₂ m t

theorem transversalNGXiW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : transversalNGXiW ω₁ ω₂ m t =
    (1 / (2 * (1 + m ^ 2) * wronskianGXiW ω₁ ω₂ t)) • gamma14PerpGXiW ω₁ ω₂ m t := by rfl

/-- Transversal vector field $W_{\gamma\xi W}$ constructed from $(\gamma_{14}^\perp)'$. -/
noncomputable def transversalWGXiW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (-1 / (2 * (1 + m ^ 2) * wronskianGXiW ω₁ ω₂ t)) • deriv (gamma14PerpGXiW ω₁ ω₂ m) t

theorem transversalWGXiW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : transversalWGXiW ω₁ ω₂ m t =
    (-1 / (2 * (1 + m ^ 2) * wronskianGXiW ω₁ ω₂ t)) • deriv (gamma14PerpGXiW ω₁ ω₂ m) t := by rfl

/-- Derivative coefficients of $N_{\gamma\xi W}$. -/
noncomputable def derivCoeffsNGXiW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let Ω := wronskianGXiW ω₁ ω₂
  fun i => (deriv (fun s => gamma14PerpGXiW ω₁ ω₂ m s i) t * Ω t -
    gamma14PerpGXiW ω₁ ω₂ m t i * deriv Ω t) / (2 * (1 + m ^ 2) * Ω t ^ 2)

theorem derivCoeffsNGXiW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNGXiW ω₁ ω₂ m t =
    let Ω := wronskianGXiW ω₁ ω₂
    fun i => (deriv (fun s => gamma14PerpGXiW ω₁ ω₂ m s i) t * Ω t -
      gamma14PerpGXiW ω₁ ω₂ m t i * deriv Ω t) / (2 * (1 + m ^ 2) * Ω t ^ 2) := by rfl

private lemma diff_param_GXiW {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    DifferentiableAt ℝ (paramFGXiW ω₁ ω₂) t ∧ DifferentiableAt ℝ (paramGGXiW ω₁ ω₂) t :=
  ⟨((Real.differentiable_sinh.differentiableAt.comp t hω₁).fun_mul
      ((Real.differentiable_sin.differentiableAt.comp t hω₂).fun_add
        (Real.differentiable_cos.differentiableAt.comp t hω₂))).div_const 2,
    (Real.differentiable_cosh.differentiableAt.comp t hω₁).div_const 2⟩

/-- Exact quotient-rule derivative of $N_{\gamma\xi W}$ when $\Omega_6(t) \neq 0$. -/
theorem deriv_transversalNGXiW {ω₁ ω₂ : ℝ → ℝ} {m t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hdω₁ : DifferentiableAt ℝ (deriv ω₁) t)
    (hω₂ : DifferentiableAt ℝ ω₂ t) (hdω₂ : DifferentiableAt ℝ (deriv ω₂) t)
    (hΩ0 : wronskianGXiW ω₁ ω₂ t ≠ 0) :
    deriv (transversalNGXiW ω₁ ω₂ m) t = derivCoeffsNGXiW ω₁ ω₂ m t := by
  obtain ⟨hf, hg⟩ := diff_param_GXiW hω₁ hω₂
  have hsn := Real.differentiable_sin.differentiableAt.comp t hω₂
  have hcs := Real.differentiable_cos.differentiableAt.comp t hω₂
  have hsh2 := Real.differentiable_sinh.differentiableAt.comp t (hω₁.const_mul 2)
  have hΩ : DifferentiableAt ℝ (wronskianGXiW ω₁ ω₂) t :=
    (((hdω₁.fun_neg.fun_mul (hsn.fun_add hcs)).fun_sub
      (((hdω₂.const_mul (1 / 2)).fun_mul (hcs.fun_sub hsn)).fun_mul hsh2)).const_mul (1 / 4))
  exact deriv_inv_scale_fin4 (by positivity) hΩ hΩ0 (diff_orthoNull14_coneCurveConstM m hf hg)

/-- Repaired Equation (3.69): $\langle \gamma_{14}^\perp, \gamma' \rangle_{E_2^4} =
-2(1 + m^2)\Omega_6$. -/
theorem innerE24_orthoNull14_deriv_GXiW {ω₁ ω₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    innerE24 (gamma14PerpGXiW ω₁ ω₂ m t)
        (deriv (coneCurveConstM (paramFGXiW ω₁ ω₂) (paramGGXiW ω₁ ω₂) m) t) =
      -2 * (1 + m ^ 2) * wronskianGXiW ω₁ ω₂ t := by
  obtain ⟨hf, hg⟩ := diff_param_GXiW hω₁ hω₂
  rw [gamma14PerpGXiW_def, innerE24_orthoNull14_deriv_coneCurveConstM m hf hg,
    wronskianGXiW_eq hω₁ hω₂]

/-- Equivalence between `transversalNGXiW` and `-transversalNOfParam` on `(f₆, g₆)`. -/
theorem transversalNGXiW_eq_neg_transversalNOfParam {ω₁ ω₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    transversalNGXiW ω₁ ω₂ m t =
      -transversalNOfParam (paramFGXiW ω₁ ω₂) (paramGGXiW ω₁ ω₂) m t := by
  rw [transversalNGXiW_def, gamma14PerpGXiW_def, transversalNOfParam_eq]
  have hinner := innerE24_orthoNull14_deriv_GXiW m hω₁ hω₂
  rw [gamma14PerpGXiW_def] at hinner; change PseudoEuclidean.e42Inner _ _ = _ at hinner
  rw [hinner, ← neg_smul, ← inv_neg, one_div]; congr 1; ring_nf

/-- Equivalence between `transversalWGXiW` and `-transversalWOfParam` on `(f₆, g₆)`. -/
theorem transversalWGXiW_eq_neg_transversalWOfParam {ω₁ ω₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    transversalWGXiW ω₁ ω₂ m t =
      -transversalWOfParam (paramFGXiW ω₁ ω₂) (paramGGXiW ω₁ ω₂) m t := by
  rw [transversalWGXiW_def, transversalWOfParam_eq]
  have hinner := innerE24_orthoNull14_deriv_GXiW m hω₁ hω₂
  rw [gamma14PerpGXiW_def] at hinner; change PseudoEuclidean.e42Inner _ _ = _ at hinner
  have hfn : (fun s => orthoNull14 (coneCurveConstM (paramFGXiW ω₁ ω₂) (paramGGXiW ω₁ ω₂) m s)) =
      gamma14PerpGXiW ω₁ ω₂ m := rfl
  rw [hinner, hfn, ← neg_smul, neg_neg]; congr 1; rw [neg_div, one_div, ← inv_neg]; congr 1; ring

/-! ### 7. The $\gamma_{\gamma\xi NW}$-Smarandache Curve (Definition 8, Eqs. (3.72)–(3.79)) -/

/-- Exact $E_2^4$ norm of $\gamma_{\gamma\xi NW}(t)$: equals
$\frac{1}{2}(\sinh(2\omega_1(t)) + \sinh(2\omega_2(t)))$. -/
theorem innerE24_smarandacheGXiNW_self (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheGXiNW F ω₁ ω₂ t) (smarandacheGXiNW F ω₁ ω₂ t) =
      (Real.sinh (2 * ω₁ t) + Real.sinh (2 * ω₂ t)) / 2 := by
  rw [smarandacheGXiNW_eq_frameCombo, innerE24_frameCombo_self, Real.sinh_two_mul,
    Real.sinh_two_mul]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp; rw [hsq]

/-- $\gamma_{\gamma\xi NW}(t) \in \mathbb{Q}_2^3$ iff $\omega_1(t) = -\omega_2(t)$. -/
theorem isNullVec_smarandacheGXiNW_iff (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    IsNullVec (smarandacheGXiNW F ω₁ ω₂ t) ↔ ω₁ t = -ω₂ t := by
  rw [isNullVec_iff, innerE24_smarandacheGXiNW_self, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [add_eq_zero_iff_eq_neg, ← Real.sinh_neg, Real.sinh_strictMono.injective.eq_iff]
  constructor <;> intro h <;> linarith

/-- Unnormalized tangent coefficients $(\alpha_1^7, \alpha_2^7, \alpha_3^7, \alpha_4^7)$
(Equation (3.73), with repaired $+\kappa_2\cosh\omega_2$ in $\alpha_1^7$). -/
noncomputable def rawTangentCoeffsGXiNW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  ![(deriv ω₁ t * Real.cosh (ω₁ t) + Real.sinh (ω₂ t) * F.κ₁ t +
      F.κ₂ t * Real.cosh (ω₂ t)) / Real.sqrt 2,
    (Real.sinh (ω₁ t) + deriv ω₂ t * Real.cosh (ω₂ t) + F.h t * Real.sinh (ω₂ t) -
      F.κ₂ t * Real.cosh (ω₁ t)) / Real.sqrt 2,
    (deriv ω₂ t * Real.sinh (ω₂ t) - F.h t * Real.cosh (ω₂ t) -
      F.κ₁ t * Real.cosh (ω₁ t)) / Real.sqrt 2,
    (-Real.cosh (ω₂ t) + deriv ω₁ t * Real.sinh (ω₁ t)) / Real.sqrt 2]

theorem rawTangentCoeffsGXiNW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    rawTangentCoeffsGXiNW F ω₁ ω₂ t =
      ![(deriv ω₁ t * Real.cosh (ω₁ t) + Real.sinh (ω₂ t) * F.κ₁ t +
          F.κ₂ t * Real.cosh (ω₂ t)) / Real.sqrt 2,
        (Real.sinh (ω₁ t) + deriv ω₂ t * Real.cosh (ω₂ t) + F.h t * Real.sinh (ω₂ t) -
          F.κ₂ t * Real.cosh (ω₁ t)) / Real.sqrt 2,
        (deriv ω₂ t * Real.sinh (ω₂ t) - F.h t * Real.cosh (ω₂ t) -
          F.κ₁ t * Real.cosh (ω₁ t)) / Real.sqrt 2,
        (-Real.cosh (ω₂ t) + deriv ω₁ t * Real.sinh (ω₁ t)) / Real.sqrt 2] := by rfl

/-- Equation (3.73): derivative of $\gamma_{\gamma\xi NW}$ in the natural Frenet frame. -/
theorem deriv_smarandacheGXiNW (F : NaturalFrenetFrame) {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    deriv (smarandacheGXiNW F ω₁ ω₂) t = F.frameCombo t
      (rawTangentCoeffsGXiNW F ω₁ ω₂ t 0) (rawTangentCoeffsGXiNW F ω₁ ω₂ t 1)
      (rawTangentCoeffsGXiNW F ω₁ ω₂ t 2) (rawTangentCoeffsGXiNW F ω₁ ω₂ t 3) := by
  have heq : smarandacheGXiNW F ω₁ ω₂ = fun s => F.frameCombo s ((Real.sinh ∘ ω₁) s /
      Real.sqrt 2) ((Real.sinh ∘ ω₂) s / Real.sqrt 2) ((Real.cosh ∘ ω₂) s / Real.sqrt 2)
      ((Real.cosh ∘ ω₁) s / Real.sqrt 2) :=
    funext fun s => smarandacheGXiNW_eq_frameCombo F ω₁ ω₂ s
  have dsh1 := ((Real.hasDerivAt_sinh (ω₁ t)).comp t hω₁.hasDerivAt).div_const (Real.sqrt 2)
  have dsh2 := ((Real.hasDerivAt_sinh (ω₂ t)).comp t hω₂.hasDerivAt).div_const (Real.sqrt 2)
  have dch2 := ((Real.hasDerivAt_cosh (ω₂ t)).comp t hω₂.hasDerivAt).div_const (Real.sqrt 2)
  have dch1 := ((Real.hasDerivAt_cosh (ω₁ t)).comp t hω₁.hasDerivAt).div_const (Real.sqrt 2)
  rw [heq, F.deriv_frameCombo dsh1.differentiableAt dsh2.differentiableAt
    dch2.differentiableAt dch1.differentiableAt, dsh1.deriv, dsh2.deriv, dch2.deriv, dch1.deriv]
  congr 1 <;> simp only [Function.comp_apply, rawTangentCoeffsGXiNW_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

/-- Exact $E_2^4$ squared velocity norm $\langle \gamma_{\gamma\xi NW}',
\gamma_{\gamma\xi NW}' \rangle$. -/
theorem innerE24_deriv_smarandacheGXiNW_self (F : NaturalFrenetFrame) {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    innerE24 (deriv (smarandacheGXiNW F ω₁ ω₂) t) (deriv (smarandacheGXiNW F ω₁ ω₂) t) =
      2 * (rawTangentCoeffsGXiNW F ω₁ ω₂ t 0 * rawTangentCoeffsGXiNW F ω₁ ω₂ t 3 +
        rawTangentCoeffsGXiNW F ω₁ ω₂ t 1 * rawTangentCoeffsGXiNW F ω₁ ω₂ t 2) := by
  rw [deriv_smarandacheGXiNW F hω₁ hω₂, innerE24_frameCombo_self]

/-- Radicand of the speed factor $M_7$ in Equation (3.74). -/
noncomputable def speedRadicandGXiNW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let α := rawTangentCoeffsGXiNW F ω₁ ω₂ t; (-(α 0 ^ 2)) - α 1 ^ 2 + α 2 ^ 2 + α 3 ^ 2

theorem speedRadicandGXiNW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    speedRadicandGXiNW F ω₁ ω₂ t =
      let α := rawTangentCoeffsGXiNW F ω₁ ω₂ t; (-(α 0 ^ 2)) - α 1 ^ 2 + α 2 ^ 2 + α 3 ^ 2 := by
  rfl

/-- Equation (3.74): frame-coordinate speed factor $M_7$ for $\gamma_{\gamma\xi NW}$. -/
noncomputable def speedFactorGXiNW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandGXiNW F ω₁ ω₂ t)

theorem speedFactorGXiNW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    speedFactorGXiNW F ω₁ ω₂ t = Real.sqrt (speedRadicandGXiNW F ω₁ ω₂ t) := by rfl

/-- Algebraic match between `frameCoordNormSq` of `rawTangentCoeffsGXiNW` and $M_7^2$. -/
theorem frameCoordNormSq_GXiNW_eq (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    let α := rawTangentCoeffsGXiNW F ω₁ ω₂ t
    frameCoordNormSq (α 0) (α 1) (α 2) (α 3) = speedRadicandGXiNW F ω₁ ω₂ t := by
  simp only [frameCoordNormSq_apply, speedRadicandGXiNW_def]

/-- Normalized tangent coefficients $(b_1^7, b_2^7, b_3^7, b_4^7)$ in Equation (3.75). -/
noncomputable def tangentCoeffsGXiNW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  let α := rawTangentCoeffsGXiNW F ω₁ ω₂ t; let M := speedFactorGXiNW F ω₁ ω₂ t
  ![α 0 / M, α 1 / M, α 2 / M, α 3 / M]

theorem tangentCoeffsGXiNW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    tangentCoeffsGXiNW F ω₁ ω₂ t = let α := rawTangentCoeffsGXiNW F ω₁ ω₂ t
      let M := speedFactorGXiNW F ω₁ ω₂ t; ![α 0 / M, α 1 / M, α 2 / M, α 3 / M] := by rfl

/-- Second-derivative frame coefficients $(c_1^7, c_2^7, c_3^7, c_4^7)$
(with $b_3^7 \kappa_2$ in $c_1^7$ and without the extraneous overall minus sign on $c_4^7$ in
Eq. (3.72f)). -/
noncomputable def accelCoeffsGXiNW (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  let b := fun s => tangentCoeffsGXiNW F ω₁ ω₂ s; let M := speedFactorGXiNW F ω₁ ω₂ t
  ![(deriv (fun s => b s 0) t + b t 1 * F.κ₁ t + b t 2 * F.κ₂ t) / M,
    (deriv (fun s => b s 1) t + b t 0 + b t 1 * F.h t - b t 3 * F.κ₂ t) / M,
    (deriv (fun s => b s 2) t - b t 2 * F.h t - b t 3 * F.κ₁ t) / M,
    (-b t 2 + deriv (fun s => b s 3) t) / M]

theorem accelCoeffsGXiNW_def (F : NaturalFrenetFrame) (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    accelCoeffsGXiNW F ω₁ ω₂ t =
      let b := fun s => tangentCoeffsGXiNW F ω₁ ω₂ s; let M := speedFactorGXiNW F ω₁ ω₂ t
      ![(deriv (fun s => b s 0) t + b t 1 * F.κ₁ t + b t 2 * F.κ₂ t) / M,
        (deriv (fun s => b s 1) t + b t 0 + b t 1 * F.h t - b t 3 * F.κ₂ t) / M,
        (deriv (fun s => b s 2) t - b t 2 * F.h t - b t 3 * F.κ₁ t) / M,
        (-b t 2 + deriv (fun s => b s 3) t) / M] := by rfl

/-- Derivative of $\xi_{\gamma_{\gamma\xi NW}} = \sum_{i=1}^4 b_i^7 E_i$ scaled by $1/M_7$. -/
theorem deriv_unitTangentGXiNW (F : NaturalFrenetFrame) {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hdω₁ : DifferentiableAt ℝ (deriv ω₁) t)
    (hω₂ : DifferentiableAt ℝ ω₂ t) (hdω₂ : DifferentiableAt ℝ (deriv ω₂) t)
    (hh : DifferentiableAt ℝ F.h t) (hk1 : DifferentiableAt ℝ F.κ₁ t)
    (hk2 : DifferentiableAt ℝ F.κ₂ t) (hpos : 0 < speedRadicandGXiNW F ω₁ ω₂ t) :
    (speedFactorGXiNW F ω₁ ω₂ t)⁻¹ • deriv (fun s => F.frameCombo s
        (tangentCoeffsGXiNW F ω₁ ω₂ s 0) (tangentCoeffsGXiNW F ω₁ ω₂ s 1)
        (tangentCoeffsGXiNW F ω₁ ω₂ s 2) (tangentCoeffsGXiNW F ω₁ ω₂ s 3)) t =
      F.frameCombo t (accelCoeffsGXiNW F ω₁ ω₂ t 0) (accelCoeffsGXiNW F ω₁ ω₂ t 1)
        (accelCoeffsGXiNW F ω₁ ω₂ t 2) (accelCoeffsGXiNW F ω₁ ω₂ t 3) := by
  have hsh1 := Real.differentiable_sinh.differentiableAt.comp t hω₁
  have hch1 := Real.differentiable_cosh.differentiableAt.comp t hω₁
  have hsh2 := Real.differentiable_sinh.differentiableAt.comp t hω₂
  have hch2 := Real.differentiable_cosh.differentiableAt.comp t hω₂
  have hα0 : DifferentiableAt ℝ (fun s => rawTangentCoeffsGXiNW F ω₁ ω₂ s 0) t :=
    (((hdω₁.fun_mul hch1).fun_add (hsh2.fun_mul hk1)).fun_add (hk2.fun_mul hch2)).div_const _
  have hα1 : DifferentiableAt ℝ (fun s => rawTangentCoeffsGXiNW F ω₁ ω₂ s 1) t :=
    (((hsh1.fun_add (hdω₂.fun_mul hch2)).fun_add (hh.fun_mul hsh2)).fun_sub
      (hk2.fun_mul hch1)).div_const _
  have hα2 : DifferentiableAt ℝ (fun s => rawTangentCoeffsGXiNW F ω₁ ω₂ s 2) t :=
    (((hdω₂.fun_mul hsh2).fun_sub (hh.fun_mul hch2)).fun_sub (hk1.fun_mul hch1)).div_const _
  have hα3 : DifferentiableAt ℝ (fun s => rawTangentCoeffsGXiNW F ω₁ ω₂ s 3) t :=
    (hch2.fun_neg.fun_add (hdω₁.fun_mul hsh1)).div_const _
  have hrad : DifferentiableAt ℝ (speedRadicandGXiNW F ω₁ ω₂) t :=
    (((hα0.fun_pow 2).fun_neg.fun_sub (hα1.fun_pow 2)).fun_add (hα2.fun_pow 2)).fun_add
      (hα3.fun_pow 2)
  have hM : DifferentiableAt ℝ (speedFactorGXiNW F ω₁ ω₂) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorGXiNW F ω₁ ω₂ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hb : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => tangentCoeffsGXiNW F ω₁ ω₂ s i) t :=
    fun i => by fin_cases i <;>
      [exact hα0.fun_div hM hM0; exact hα1.fun_div hM hM0;
       exact hα2.fun_div hM hM0; exact hα3.fun_div hM hM0]
  rw [F.deriv_frameCombo (hb 0) (hb 1) (hb 2) (hb 3)]
  ext i; simp only [accelCoeffsGXiNW_def,
    PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Representation function $f_7$ in Equation (3.76). -/
noncomputable def paramFGXiNW (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sinh (ω₁ t) + Real.cosh (ω₂ t)) / (2 * Real.sqrt 2)

theorem paramFGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    paramFGXiNW ω₁ ω₂ t = (Real.sinh (ω₁ t) + Real.cosh (ω₂ t)) / (2 * Real.sqrt 2) := by rfl

/-- Representation function $g_7$ in Equation (3.76). -/
noncomputable def paramGGXiNW (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sinh (ω₂ t) + Real.cosh (ω₁ t)) / (2 * Real.sqrt 2)

theorem paramGGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) :
    paramGGXiNW ω₁ ω₂ t = (Real.sinh (ω₂ t) + Real.cosh (ω₁ t)) / (2 * Real.sqrt 2) := by rfl

/-- Wronskian $\Omega_7 = f_7 g_7' - f_7' g_7$ in Equation (3.76). -/
noncomputable def wronskianGXiNW (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 8) * ((deriv ω₁ t + deriv ω₂ t) * Real.sinh (ω₁ t - ω₂ t) - deriv ω₁ t + deriv ω₂ t)

theorem wronskianGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (t : ℝ) : wronskianGXiNW ω₁ ω₂ t =
    (1 / 8) * ((deriv ω₁ t + deriv ω₂ t) * Real.sinh (ω₁ t - ω₂ t) -
      deriv ω₁ t + deriv ω₂ t) := by rfl

/-- Proof of Equation (3.76): $f_7 g_7' - f_7' g_7 = \Omega_7$. -/
theorem wronskianGXiNW_eq {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    paramFGXiNW ω₁ ω₂ t * deriv (paramGGXiNW ω₁ ω₂) t -
      deriv (paramFGXiNW ω₁ ω₂) t * paramGGXiNW ω₁ ω₂ t = wronskianGXiNW ω₁ ω₂ t := by
  have df : HasDerivAt (paramFGXiNW ω₁ ω₂)
      ((Real.cosh (ω₁ t) * deriv ω₁ t + Real.sinh (ω₂ t) * deriv ω₂ t) / (2 * Real.sqrt 2)) t :=
    (((Real.hasDerivAt_sinh (ω₁ t)).comp t hω₁.hasDerivAt).add
      ((Real.hasDerivAt_cosh (ω₂ t)).comp t hω₂.hasDerivAt)).div_const _
  have dg : HasDerivAt (paramGGXiNW ω₁ ω₂)
      ((Real.cosh (ω₂ t) * deriv ω₂ t + Real.sinh (ω₁ t) * deriv ω₁ t) / (2 * Real.sqrt 2)) t :=
    (((Real.hasDerivAt_sinh (ω₂ t)).comp t hω₂.hasDerivAt).add
      ((Real.hasDerivAt_cosh (ω₁ t)).comp t hω₁.hasDerivAt)).div_const _
  rw [df.deriv, dg.deriv]
  have hden : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 ^ 2 by ring]
  have hch1 := Real.cosh_sq_sub_sinh_sq (ω₁ t); have hch2 := Real.cosh_sq_sub_sinh_sq (ω₂ t)
  simp only [paramFGXiNW_def, paramGGXiNW_def, wronskianGXiNW_def, Real.sinh_sub]
  rw [div_mul_div_comm, div_mul_div_comm, hden, div_sub_div_same, one_div, inv_mul_eq_div]
  linear_combination (-deriv ω₁ t * hch1 + deriv ω₂ t * hch2) / 8

/-- Orthogonal null field $\gamma_{14}^\perp$ for $\gamma_{\gamma\xi NW}$ (Equation (3.78)). -/
noncomputable def gamma14PerpGXiNW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  orthoNull14 (coneCurveConstM (paramFGXiNW ω₁ ω₂) (paramGGXiNW ω₁ ω₂) m t)

theorem gamma14PerpGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : gamma14PerpGXiNW ω₁ ω₂ m t =
    orthoNull14 (coneCurveConstM (paramFGXiNW ω₁ ω₂) (paramGGXiNW ω₁ ω₂) m t) := by rfl

/-- Equation (3.78): transversal vector field $N_{\gamma\xi NW}$. -/
noncomputable def transversalNGXiNW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (1 / (2 * (1 + m ^ 2) * wronskianGXiNW ω₁ ω₂ t)) • gamma14PerpGXiNW ω₁ ω₂ m t

theorem transversalNGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : transversalNGXiNW ω₁ ω₂ m t =
    (1 / (2 * (1 + m ^ 2) * wronskianGXiNW ω₁ ω₂ t)) • gamma14PerpGXiNW ω₁ ω₂ m t := by rfl

/-- Equation (3.79): transversal vector field $W_{\gamma\xi NW}$. -/
noncomputable def transversalWGXiNW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let df := deriv (paramFGXiNW ω₁ ω₂) t; let dg := deriv (paramGGXiNW ω₁ ω₂) t
  (-1 / (2 * (1 + m ^ 2) * wronskianGXiNW ω₁ ω₂ t)) •
    ![dg - m * df, -df - m * dg, -dg - m * df, df - m * dg]

theorem transversalWGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : transversalWGXiNW ω₁ ω₂ m t =
    let df := deriv (paramFGXiNW ω₁ ω₂) t; let dg := deriv (paramGGXiNW ω₁ ω₂) t
    (-1 / (2 * (1 + m ^ 2) * wronskianGXiNW ω₁ ω₂ t)) •
      ![dg - m * df, -df - m * dg, -dg - m * df, df - m * dg] := by rfl

/-- Derivative coefficients of $N_{\gamma\xi NW}$. -/
noncomputable def derivCoeffsNGXiNW (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let Ω := wronskianGXiNW ω₁ ω₂
  fun i => (deriv (fun s => gamma14PerpGXiNW ω₁ ω₂ m s i) t * Ω t -
    gamma14PerpGXiNW ω₁ ω₂ m t i * deriv Ω t) / (2 * (1 + m ^ 2) * Ω t ^ 2)

theorem derivCoeffsNGXiNW_def (ω₁ ω₂ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNGXiNW ω₁ ω₂ m t =
    let Ω := wronskianGXiNW ω₁ ω₂
    fun i => (deriv (fun s => gamma14PerpGXiNW ω₁ ω₂ m s i) t * Ω t -
      gamma14PerpGXiNW ω₁ ω₂ m t i * deriv Ω t) / (2 * (1 + m ^ 2) * Ω t ^ 2) := by rfl

private lemma diff_param_GXiNW {ω₁ ω₂ : ℝ → ℝ} {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    DifferentiableAt ℝ (paramFGXiNW ω₁ ω₂) t ∧ DifferentiableAt ℝ (paramGGXiNW ω₁ ω₂) t :=
  ⟨((Real.differentiable_sinh.differentiableAt.comp t hω₁).fun_add
      (Real.differentiable_cosh.differentiableAt.comp t hω₂)).div_const _,
    ((Real.differentiable_sinh.differentiableAt.comp t hω₂).fun_add
      (Real.differentiable_cosh.differentiableAt.comp t hω₁)).div_const _⟩

/-- Exact quotient-rule derivative of $N_{\gamma\xi NW}$ when $\Omega_7(t) \neq 0$. -/
theorem deriv_transversalNGXiNW {ω₁ ω₂ : ℝ → ℝ} {m t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hdω₁ : DifferentiableAt ℝ (deriv ω₁) t)
    (hω₂ : DifferentiableAt ℝ ω₂ t) (hdω₂ : DifferentiableAt ℝ (deriv ω₂) t)
    (hΩ0 : wronskianGXiNW ω₁ ω₂ t ≠ 0) :
    deriv (transversalNGXiNW ω₁ ω₂ m) t = derivCoeffsNGXiNW ω₁ ω₂ m t := by
  obtain ⟨hf, hg⟩ := diff_param_GXiNW hω₁ hω₂
  have hsh := Real.differentiable_sinh.differentiableAt.comp t (hω₁.fun_sub hω₂)
  have hΩ : DifferentiableAt ℝ (wronskianGXiNW ω₁ ω₂) t :=
    ((((hdω₁.fun_add hdω₂).fun_mul hsh).fun_sub hdω₁).fun_add hdω₂).const_mul (1 / 8)
  exact deriv_inv_scale_fin4 (by positivity) hΩ hΩ0 (diff_orthoNull14_coneCurveConstM m hf hg)

/-- Repaired Equation (3.77): $\langle \gamma_{14}^\perp, \gamma' \rangle_{E_2^4} =
-2(1 + m^2)\Omega_7$. -/
theorem innerE24_orthoNull14_deriv_GXiNW {ω₁ ω₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    innerE24 (gamma14PerpGXiNW ω₁ ω₂ m t)
        (deriv (coneCurveConstM (paramFGXiNW ω₁ ω₂) (paramGGXiNW ω₁ ω₂) m) t) =
      -2 * (1 + m ^ 2) * wronskianGXiNW ω₁ ω₂ t := by
  obtain ⟨hf, hg⟩ := diff_param_GXiNW hω₁ hω₂
  rw [gamma14PerpGXiNW_def, innerE24_orthoNull14_deriv_coneCurveConstM m hf hg,
    wronskianGXiNW_eq hω₁ hω₂]

/-- Equivalence between `transversalNGXiNW` and `-transversalNOfParam` on `(f₇, g₇)`. -/
theorem transversalNGXiNW_eq_neg_transversalNOfParam {ω₁ ω₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    transversalNGXiNW ω₁ ω₂ m t =
      -transversalNOfParam (paramFGXiNW ω₁ ω₂) (paramGGXiNW ω₁ ω₂) m t := by
  rw [transversalNGXiNW_def, gamma14PerpGXiNW_def, transversalNOfParam_eq]
  have hinner := innerE24_orthoNull14_deriv_GXiNW m hω₁ hω₂
  rw [gamma14PerpGXiNW_def] at hinner; change PseudoEuclidean.e42Inner _ _ = _ at hinner
  rw [hinner, ← neg_smul, ← inv_neg, one_div]; congr 1; ring_nf

/-- Equivalence between `transversalWGXiNW` and `-transversalWOfParam` on `(f₇, g₇)`. -/
theorem transversalWGXiNW_eq_neg_transversalWOfParam {ω₁ ω₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hω₁ : DifferentiableAt ℝ ω₁ t) (hω₂ : DifferentiableAt ℝ ω₂ t) :
    transversalWGXiNW ω₁ ω₂ m t =
      -transversalWOfParam (paramFGXiNW ω₁ ω₂) (paramGGXiNW ω₁ ω₂) m t := by
  obtain ⟨hf, hg⟩ := diff_param_GXiNW hω₁ hω₂
  rw [transversalWGXiNW_def, transversalWOfParam_eq]
  have hinner := innerE24_orthoNull14_deriv_GXiNW m hω₁ hω₂
  rw [gamma14PerpGXiNW_def] at hinner; change PseudoEuclidean.e42Inner _ _ = _ at hinner
  have hd := deriv_orthoNull14 (diff_coneCurveConstM m hf hg)
  rw [deriv_coneCurveConstM m hf hg, orthoNull14_coneCurveConstM] at hd
  rw [hinner, hd, ← neg_smul, neg_neg]
  dsimp only; rw [neg_div, one_div, ← inv_neg]; congr 1; congr 1; ring

end Papers.arxiv_2512_22204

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
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Frame Smarandache Curves ($\gamma_{\gamma\zeta N}$ and $\gamma_{\xi NW}$)

Formalizes Definitions 5–6 and Equations (3.40)–(3.61) for $\gamma_{\gamma\zeta N}$ and
$\gamma_{\xi NW}$ in Section 3 of Fatma Almaz and Bilal Tekyoldaş, *Smarandache curves and
their properties on null curves in lightlike cone space $\mathbb{Q}_{2}^{3}$*
(`arXiv:2512.22204v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Source repairs**: (1) Eqs. (3.41)–(3.43): $+\kappa_2\gamma_3$ belongs in the $\gamma$-component
  $(\gamma_1' + \kappa_1\gamma_2 + \kappa_2\gamma_3)$ rather than the $\xi$-component;
  (2) Eq. (3.49): $\langle \gamma_{14}^\perp, \gamma' \rangle_{E_2^4} = -2(1+m^2)\Omega_4$
  (`innerE24_orthoNull14_deriv_GZetaN`), so `transversalNGZetaN`/`transversalWGZetaN` match
  `-transversalNOfParam`/`transversalWOfParam`; (3) `accelCoeffsXiNW` and
  `deriv_unitTangentXiNW` compute the $t$-derivative of $\xi_{\gamma_{\xi NW}}$ without the
  outer $(M_5)^{-1}$ chain-rule factor (giving $M_5, M_5^2$ denominators rather than
  $M_5^2, M_5^3$ in Eq. (3.52e)), and `accelCoeffsXiNW` omits the extraneous overall minus sign
  on $c_4^5$.
- **Refutations**: Theorems 4–5 conflate Frenet-frame and ambient $E_2^4$-Cartesian
  coordinates under $(+,+,-,-)$ and treat $\gamma_{\gamma\xi N}, \gamma_{\xi NW}$ as
  unit-speed null curves on $\mathbb{Q}_2^3$; refuted in `Counterexamples.lean` and `README.md`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2512_22204

private lemma diff_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (coneCurveConstM f g m) t := by
  refine differentiableAt_pi.mpr fun i => ?_; fin_cases i
  · convert hf.fun_add (hg.const_mul m) using 1; funext s; simp
  · convert hg.fun_sub (hf.const_mul m) using 1; funext s; simp
  · convert hf.fun_sub (hg.const_mul m) using 1; funext s; simp
  · convert hg.fun_add (hf.const_mul m) using 1; funext s; simp

private lemma diff_orthoNull14_coneCurve {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ∀ i : Fin 4, DifferentiableAt ℝ (fun s => orthoNull14 (coneCurveConstM f g m s) i) t := by
  have hc := differentiableAt_pi.mp (diff_coneCurveConstM m hf hg)
  intro i; fin_cases i
  · convert hc 1 using 1; funext s; simp
  · convert (hc 0).fun_neg using 1; funext s; simp
  · convert (hc 3).fun_neg using 1; funext s; simp
  · convert hc 2 using 1; funext s; simp

/-! ### 1. The $\gamma\zeta N$-Smarandache Curve (Definition 5, Equations (3.40)–(3.53)) -/

/-- Frame coefficients $(\gamma_1, \gamma_2, \gamma_3)$ for $\gamma_{\gamma\zeta N}$. -/
noncomputable def coeffsGZetaN (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![Real.sin (Φ₁ t) / Real.sinh (Φ₂ t), Real.cos (Φ₁ t) / Real.sinh (Φ₂ t),
    Real.cosh (Φ₂ t) / Real.sinh (Φ₂ t)]
theorem coeffsGZetaN_def (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : coeffsGZetaN Φ₁ Φ₂ t =
    ![Real.sin (Φ₁ t) / Real.sinh (Φ₂ t), Real.cos (Φ₁ t) / Real.sinh (Φ₂ t),
      Real.cosh (Φ₂ t) / Real.sinh (Φ₂ t)] := by rfl

private lemma coeffsGZetaN_hasDeriv {Φ₁ Φ₂ : ℝ → ℝ} {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hs : Real.sinh (Φ₂ t) ≠ 0) :
    HasDerivAt (fun s => coeffsGZetaN Φ₁ Φ₂ s 0)
        ((Real.cos (Φ₁ t) * deriv Φ₁ t * Real.sinh (Φ₂ t) -
          Real.sin (Φ₁ t) * Real.cosh (Φ₂ t) * deriv Φ₂ t) / Real.sinh (Φ₂ t) ^ 2) t ∧
    HasDerivAt (fun s => coeffsGZetaN Φ₁ Φ₂ s 1)
        ((-Real.sin (Φ₁ t) * deriv Φ₁ t * Real.sinh (Φ₂ t) -
          Real.cos (Φ₁ t) * Real.cosh (Φ₂ t) * deriv Φ₂ t) / Real.sinh (Φ₂ t) ^ 2) t ∧
    HasDerivAt (fun s => coeffsGZetaN Φ₁ Φ₂ s 2) (-deriv Φ₂ t / Real.sinh (Φ₂ t) ^ 2) t := by
  have dsh := (Real.hasDerivAt_sinh (Φ₂ t)).comp t hΦ₂.hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · convert ((Real.hasDerivAt_sin (Φ₁ t)).comp t hΦ₁.hasDerivAt).fun_div dsh hs using 1 <;>
      [rfl; (dsimp; ring)]
  · convert ((Real.hasDerivAt_cos (Φ₁ t)).comp t hΦ₁.hasDerivAt).fun_div dsh hs using 1 <;>
      [rfl; (dsimp; ring)]
  · convert ((Real.hasDerivAt_cosh (Φ₂ t)).comp t hΦ₂.hasDerivAt).fun_div dsh hs using 1 <;>
      [rfl; skip]
    have hch := Real.cosh_sq_sub_sinh_sq (Φ₂ t); dsimp; field_simp [hs]
    linear_combination (deriv Φ₂ t) * hch

/-- Exact $E_2^4$ quadratic norm of $\gamma_{\gamma\zeta N}(t)$. -/
theorem innerE24_smarandacheGZetaN_self (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheGZetaN F Φ₁ Φ₂ t) (smarandacheGZetaN F Φ₁ Φ₂ t) =
      2 * Real.cos (Φ₁ t) * Real.cosh (Φ₂ t) / Real.sinh (Φ₂ t) ^ 2 := by
  rw [smarandacheGZetaN_eq_frameCombo, innerE24_frameCombo_self]; ring

/-- Nullity criterion for $\gamma_{\gamma\zeta N}(t)$ when $\sinh\Phi_2(t) \neq 0$. -/
theorem isNullVec_smarandacheGZetaN_iff (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) {t : ℝ}
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    IsNullVec (smarandacheGZetaN F Φ₁ Φ₂ t) ↔ Real.cos (Φ₁ t) = 0 := by
  rw [isNullVec_iff, innerE24_smarandacheGZetaN_self, div_eq_zero_iff]
  simp [pow_ne_zero 2 hsinh, ne_of_gt (Real.cosh_pos (Φ₂ t))]

/-- Repaired Equation (3.41): derivative of $\gamma_{\gamma\zeta N}$ in the natural Frenet frame. -/
theorem deriv_smarandacheGZetaN (F : NaturalFrenetFrame) {Φ₁ Φ₂ : ℝ → ℝ} {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
    let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2
    deriv (smarandacheGZetaN F Φ₁ Φ₂) t =
      F.frameCombo t (deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t)
        (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) (deriv γ₃ t - F.h t * γ₃ t) (-γ₃ t) := by
  obtain ⟨hc0, hc1, hc2⟩ := coeffsGZetaN_hasDeriv hΦ₁ hΦ₂ hsinh
  have heq : smarandacheGZetaN F Φ₁ Φ₂ = fun s => F.frameCombo s
      (coeffsGZetaN Φ₁ Φ₂ s 0) (coeffsGZetaN Φ₁ Φ₂ s 1) (coeffsGZetaN Φ₁ Φ₂ s 2) 0 :=
    funext (smarandacheGZetaN_eq_frameCombo F Φ₁ Φ₂)
  rw [heq, F.deriv_frameCombo hc0.differentiableAt hc1.differentiableAt
    hc2.differentiableAt (differentiableAt_const 0), deriv_const']
  congr 1 <;> ring

/-- Squared velocity norm $\langle \gamma_{\gamma\zeta N}', \gamma_{\gamma\zeta N}' \rangle$. -/
theorem innerE24_deriv_smarandacheGZetaN_self (F : NaturalFrenetFrame) {Φ₁ Φ₂ : ℝ → ℝ} {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
    let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2
    innerE24 (deriv (smarandacheGZetaN F Φ₁ Φ₂) t) (deriv (smarandacheGZetaN F Φ₁ Φ₂) t) =
      2 * (-(deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t) * γ₃ t +
        (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) * (deriv γ₃ t - F.h t * γ₃ t)) := by
  rw [deriv_smarandacheGZetaN F hΦ₁ hΦ₂ hsinh, innerE24_frameCombo_self]; ring

/-- Radicand of the speed factor $M_4$ (repaired Eq. (3.42)). -/
noncomputable def speedRadicandGZetaN (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
  let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2;
  -(deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t) ^ 2 -
    (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) ^ 2 + (deriv γ₃ t - F.h t * γ₃ t) ^ 2 + γ₃ t ^ 2
theorem speedRadicandGZetaN_def (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    speedRadicandGZetaN F Φ₁ Φ₂ t =
      let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
      let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2;
      -(deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t) ^ 2 -
        (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) ^ 2 + (deriv γ₃ t - F.h t * γ₃ t) ^ 2 +
        γ₃ t ^ 2 := by rfl

/-- Frame-coordinate speed factor $M_4$ for $\gamma_{\gamma\zeta N}$. -/
noncomputable def speedFactorGZetaN (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandGZetaN F Φ₁ Φ₂ t)
theorem speedFactorGZetaN_def (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    speedFactorGZetaN F Φ₁ Φ₂ t = Real.sqrt (speedRadicandGZetaN F Φ₁ Φ₂ t) := by rfl

/-- Algebraic match between `frameCoordNormSq` of the velocity coordinates and $M_4^2$. -/
theorem frameCoordNormSq_GZetaN_eq (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
    let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2
    frameCoordNormSq (deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t)
        (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) (deriv γ₃ t - F.h t * γ₃ t) (-γ₃ t) =
      speedRadicandGZetaN F Φ₁ Φ₂ t := by
  simp only [frameCoordNormSq_apply, speedRadicandGZetaN_def]; ring

/-- Normalized tangent coefficients $(g_1^4, g_2^4, g_3^4, g_4^4)$ (Eq. (3.43), repaired). -/
noncomputable def tangentCoeffsGZetaN (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
  let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2; let M := speedFactorGZetaN F Φ₁ Φ₂ t
  ![(deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t) / M, (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) / M,
    (deriv γ₃ t - F.h t * γ₃ t) / M, -γ₃ t / M]
theorem tangentCoeffsGZetaN_def (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    tangentCoeffsGZetaN F Φ₁ Φ₂ t =
      let γ₁ := fun s => coeffsGZetaN Φ₁ Φ₂ s 0; let γ₂ := fun s => coeffsGZetaN Φ₁ Φ₂ s 1
      let γ₃ := fun s => coeffsGZetaN Φ₁ Φ₂ s 2; let M := speedFactorGZetaN F Φ₁ Φ₂ t
      ![(deriv γ₁ t + F.κ₁ t * γ₂ t + F.κ₂ t * γ₃ t) / M, (γ₁ t + deriv γ₂ t + F.h t * γ₂ t) / M,
        (deriv γ₃ t - F.h t * γ₃ t) / M, -γ₃ t / M] := by rfl

/-- Second-derivative coefficients $(b_1^4, b_2^4, b_3^4, b_4^4)$ in Equation (3.44). -/
noncomputable def accelCoeffsGZetaN (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  let g := fun s => tangentCoeffsGZetaN F Φ₁ Φ₂ s; let M := speedFactorGZetaN F Φ₁ Φ₂ t
  ![(deriv (fun s => g s 0) t + g t 1 * F.κ₁ t + F.κ₂ t * g t 2) / M,
    (deriv (fun s => g s 1) t + g t 0 + g t 1 * F.h t - F.κ₂ t * g t 3) / M,
    (deriv (fun s => g s 2) t - g t 2 * F.h t - F.κ₁ t * g t 3) / M,
    (-g t 2 + deriv (fun s => g s 3) t) / M]
theorem accelCoeffsGZetaN_def (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    accelCoeffsGZetaN F Φ₁ Φ₂ t =
      let g := fun s => tangentCoeffsGZetaN F Φ₁ Φ₂ s; let M := speedFactorGZetaN F Φ₁ Φ₂ t
      ![(deriv (fun s => g s 0) t + g t 1 * F.κ₁ t + F.κ₂ t * g t 2) / M,
        (deriv (fun s => g s 1) t + g t 0 + g t 1 * F.h t - F.κ₂ t * g t 3) / M,
        (deriv (fun s => g s 2) t - g t 2 * F.h t - F.κ₁ t * g t 3) / M,
        (-g t 2 + deriv (fun s => g s 3) t) / M] := by rfl

/-- Equation (3.44): derivative of $\xi_{\gamma_{\gamma\zeta N}}$ scaled by $1/M_4$. -/
theorem deriv_unitTangentGZetaN (F : NaturalFrenetFrame) {Φ₁ Φ₂ : ℝ → ℝ} {t : ℝ}
    (hΦ₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Φ₁ s) (hdΦ₁ : DifferentiableAt ℝ (deriv Φ₁) t)
    (hΦ₂ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Φ₂ s) (hdΦ₂ : DifferentiableAt ℝ (deriv Φ₂) t)
    (hh : DifferentiableAt ℝ F.h t) (hk1 : DifferentiableAt ℝ F.κ₁ t)
    (hk2 : DifferentiableAt ℝ F.κ₂ t) (hsinh : Real.sinh (Φ₂ t) ≠ 0)
    (hpos : 0 < speedRadicandGZetaN F Φ₁ Φ₂ t) :
    (speedFactorGZetaN F Φ₁ Φ₂ t)⁻¹ •
      deriv (fun s => F.frameCombo s
        (tangentCoeffsGZetaN F Φ₁ Φ₂ s 0) (tangentCoeffsGZetaN F Φ₁ Φ₂ s 1)
        (tangentCoeffsGZetaN F Φ₁ Φ₂ s 2) (tangentCoeffsGZetaN F Φ₁ Φ₂ s 3)) t =
      F.frameCombo t
        (accelCoeffsGZetaN F Φ₁ Φ₂ t 0) (accelCoeffsGZetaN F Φ₁ Φ₂ t 1)
        (accelCoeffsGZetaN F Φ₁ Φ₂ t 2) (accelCoeffsGZetaN F Φ₁ Φ₂ t 3) := by
  have hΦ₁t := hΦ₁.self_of_nhds; have hΦ₂t := hΦ₂.self_of_nhds
  obtain ⟨dc0, dc1, dc2⟩ := coeffsGZetaN_hasDeriv hΦ₁t hΦ₂t hsinh
  have hsh_ev := (Real.continuous_sinh.continuousAt.comp hΦ₂t.continuousAt).eventually_ne hsinh
  have hd_ev : ∀ᶠ s in 𝓝 t,
      deriv (fun r => coeffsGZetaN Φ₁ Φ₂ r 0) s = (Real.cos (Φ₁ s) * deriv Φ₁ s *
        Real.sinh (Φ₂ s) - Real.sin (Φ₁ s) * Real.cosh (Φ₂ s) * deriv Φ₂ s) /
        Real.sinh (Φ₂ s) ^ 2 ∧
      deriv (fun r => coeffsGZetaN Φ₁ Φ₂ r 1) s = (-Real.sin (Φ₁ s) * deriv Φ₁ s *
        Real.sinh (Φ₂ s) - Real.cos (Φ₁ s) * Real.cosh (Φ₂ s) * deriv Φ₂ s) /
        Real.sinh (Φ₂ s) ^ 2 ∧
      deriv (fun r => coeffsGZetaN Φ₁ Φ₂ r 2) s = -deriv Φ₂ s / Real.sinh (Φ₂ s) ^ 2 := by
    filter_upwards [hΦ₁, hΦ₂, hsh_ev] with s hs1 hs2 hshs
    obtain ⟨d0, d1, d2⟩ := coeffsGZetaN_hasDeriv hs1 hs2 hshs; exact ⟨d0.deriv, d1.deriv, d2.deriv⟩
  have hsh2 : Real.sinh (Φ₂ t) ^ 2 ≠ 0 := pow_ne_zero 2 hsinh
  have hsin1 := Real.differentiable_sin.differentiableAt.comp t hΦ₁t
  have hcos1 := Real.differentiable_cos.differentiableAt.comp t hΦ₁t
  have hsh2d := Real.differentiable_sinh.differentiableAt.comp t hΦ₂t
  have hch2d := Real.differentiable_cosh.differentiableAt.comp t hΦ₂t
  have hdc0 : DifferentiableAt ℝ (fun s => deriv (fun r => coeffsGZetaN Φ₁ Φ₂ r 0) s) t :=
    ((((hcos1.fun_mul hdΦ₁).fun_mul hsh2d).fun_sub ((hsin1.fun_mul hch2d).fun_mul hdΦ₂)).fun_div
      (hsh2d.fun_pow 2) hsh2).congr_of_eventuallyEq (hd_ev.mono fun _ h => h.1)
  have hdc1 : DifferentiableAt ℝ (fun s => deriv (fun r => coeffsGZetaN Φ₁ Φ₂ r 1) s) t :=
    ((((hsin1.fun_neg.fun_mul hdΦ₁).fun_mul hsh2d).fun_sub
      ((hcos1.fun_mul hch2d).fun_mul hdΦ₂)).fun_div (hsh2d.fun_pow 2) hsh2).congr_of_eventuallyEq
      (hd_ev.mono fun _ h => h.2.1)
  have hdc2 : DifferentiableAt ℝ (fun s => deriv (fun r => coeffsGZetaN Φ₁ Φ₂ r 2) s) t :=
    (hdΦ₂.fun_neg.fun_div (hsh2d.fun_pow 2) hsh2).congr_of_eventuallyEq
      (hd_ev.mono fun _ h => h.2.2)
  have hn0 := (hdc0.fun_add (hk1.fun_mul dc1.differentiableAt)).fun_add
    (hk2.fun_mul dc2.differentiableAt)
  have hn1 := (dc0.differentiableAt.fun_add hdc1).fun_add (hh.fun_mul dc1.differentiableAt)
  have hn2 := hdc2.fun_sub (hh.fun_mul dc2.differentiableAt)
  have hrad : DifferentiableAt ℝ (speedRadicandGZetaN F Φ₁ Φ₂) t :=
    (((hn0.fun_pow 2).fun_neg.fun_sub (hn1.fun_pow 2)).fun_add (hn2.fun_pow 2)).fun_add
      (dc2.differentiableAt.fun_pow 2)
  have hM : DifferentiableAt ℝ (speedFactorGZetaN F Φ₁ Φ₂) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorGZetaN F Φ₁ Φ₂ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hg0 : DifferentiableAt ℝ (fun s => tangentCoeffsGZetaN F Φ₁ Φ₂ s 0) t :=
    hn0.fun_div hM hM0
  have hg1 : DifferentiableAt ℝ (fun s => tangentCoeffsGZetaN F Φ₁ Φ₂ s 1) t :=
    hn1.fun_div hM hM0
  have hg2 : DifferentiableAt ℝ (fun s => tangentCoeffsGZetaN F Φ₁ Φ₂ s 2) t :=
    hn2.fun_div hM hM0
  have hg3 : DifferentiableAt ℝ (fun s => tangentCoeffsGZetaN F Φ₁ Φ₂ s 3) t :=
    dc2.differentiableAt.fun_neg.fun_div hM hM0
  rw [F.deriv_frameCombo hg0 hg1 hg2 hg3]
  ext i
  simp only [accelCoeffsGZetaN_def, tangentCoeffsGZetaN_def,
    PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cone coordinate parameter $f$ for $\gamma_{\gamma\zeta N}$ (Eq. (3.45)). -/
noncomputable def paramFGZetaN (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sin (Φ₁ t) + Real.cosh (Φ₂ t)) / (2 * Real.sinh (Φ₂ t))
theorem paramFGZetaN_def (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : paramFGZetaN Φ₁ Φ₂ t =
    (Real.sin (Φ₁ t) + Real.cosh (Φ₂ t)) / (2 * Real.sinh (Φ₂ t)) := by rfl

/-- Cone coordinate parameter $g$ for $\gamma_{\gamma\zeta N}$ (Eq. (3.45)). -/
noncomputable def paramGGZetaN (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos (Φ₁ t) / (2 * Real.sinh (Φ₂ t))
theorem paramGGZetaN_def (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) :
    paramGGZetaN Φ₁ Φ₂ t = Real.cos (Φ₁ t) / (2 * Real.sinh (Φ₂ t)) := by rfl

/-- Wronskian $\Omega_4 = f g' - f' g$ for $\gamma_{\gamma\zeta N}$ (Eq. (3.46)). -/
noncomputable def wronskianGZetaN (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramFGZetaN Φ₁ Φ₂ t * deriv (paramGGZetaN Φ₁ Φ₂) t -
    deriv (paramFGZetaN Φ₁ Φ₂) t * paramGGZetaN Φ₁ Φ₂ t
theorem wronskianGZetaN_def (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) : wronskianGZetaN Φ₁ Φ₂ t =
    paramFGZetaN Φ₁ Φ₂ t * deriv (paramGGZetaN Φ₁ Φ₂) t -
      deriv (paramFGZetaN Φ₁ Φ₂) t * paramGGZetaN Φ₁ Φ₂ t := by rfl

/-- Exact evaluation of $\Omega_4 = f g' - f' g$ for $\gamma_{\gamma\zeta N}$. -/
theorem wronskianGZetaN_eq {Φ₁ Φ₂ : ℝ → ℝ} {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    wronskianGZetaN Φ₁ Φ₂ t =
      (-(1 + Real.sin (Φ₁ t) * Real.cosh (Φ₂ t)) * deriv Φ₁ t -
        Real.cos (Φ₁ t) * Real.sinh (Φ₂ t) * deriv Φ₂ t) / (4 * Real.sinh (Φ₂ t) ^ 2) := by
  have h2s : 2 * Real.sinh (Φ₂ t) ≠ 0 := mul_ne_zero two_ne_zero hsinh
  have hdf := (((Real.hasDerivAt_sin (Φ₁ t)).comp t hΦ₁.hasDerivAt).fun_add
    ((Real.hasDerivAt_cosh (Φ₂ t)).comp t hΦ₂.hasDerivAt)).fun_div
    (((Real.hasDerivAt_sinh (Φ₂ t)).comp t hΦ₂.hasDerivAt).const_mul 2) h2s
  have hdg := ((Real.hasDerivAt_cos (Φ₁ t)).comp t hΦ₁.hasDerivAt).fun_div
    (((Real.hasDerivAt_sinh (Φ₂ t)).comp t hΦ₂.hasDerivAt).const_mul 2) h2s
  rw [wronskianGZetaN_def, paramFGZetaN_def, paramGGZetaN_def,
    show deriv (paramFGZetaN Φ₁ Φ₂) t = _ from hdf.deriv,
    show deriv (paramGGZetaN Φ₁ Φ₂) t = _ from hdg.deriv,
    (Real.sin_sq_add_cos_sq (Φ₁ t)).symm]
  dsimp; field_simp [hsinh]; ring

/-- Orthogonal null field $\gamma_{14}^\perp$ for $\gamma_{\gamma\zeta N}$ (Eq. (3.47)). -/
noncomputable def gamma14PerpGZetaN (Φ₁ Φ₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  orthoNull14 (coneCurveConstM (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t)
theorem gamma14PerpGZetaN_def (Φ₁ Φ₂ : ℝ → ℝ) (m t : ℝ) : gamma14PerpGZetaN Φ₁ Φ₂ m t =
    orthoNull14 (coneCurveConstM (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t) := by rfl

/-- Equation (3.50): transversal field $N_{\gamma\zeta N}$. -/
noncomputable def transversalNGZetaN (Φ₁ Φ₂ Ω₄ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (1 / (2 * (1 + m ^ 2) * Ω₄ t)) • gamma14PerpGZetaN Φ₁ Φ₂ m t
theorem transversalNGZetaN_def (Φ₁ Φ₂ Ω₄ : ℝ → ℝ) (m t : ℝ) : transversalNGZetaN Φ₁ Φ₂ Ω₄ m t =
    (1 / (2 * (1 + m ^ 2) * Ω₄ t)) • gamma14PerpGZetaN Φ₁ Φ₂ m t := by rfl

/-- Equation (3.48): transversal field $W_{\gamma\zeta N}$. -/
noncomputable def transversalWGZetaN (Φ₁ Φ₂ Ω₄ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (1 / (2 * (1 + m ^ 2) * Ω₄ t)) • deriv (gamma14PerpGZetaN Φ₁ Φ₂ m) t
theorem transversalWGZetaN_def (Φ₁ Φ₂ Ω₄ : ℝ → ℝ) (m t : ℝ) : transversalWGZetaN Φ₁ Φ₂ Ω₄ m t =
    (1 / (2 * (1 + m ^ 2) * Ω₄ t)) • deriv (gamma14PerpGZetaN Φ₁ Φ₂ m) t := by rfl

/-- Repaired derivative coefficients $n_i^{4\prime}$ of $N_{\gamma\zeta N}$ (Eq. (3.51)). -/
noncomputable def derivCoeffsNGZetaN (Φ₁ Φ₂ Ω₄ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  fun i => (deriv (fun s => gamma14PerpGZetaN Φ₁ Φ₂ m s i) t * Ω₄ t -
    gamma14PerpGZetaN Φ₁ Φ₂ m t i * deriv Ω₄ t) / (2 * (1 + m ^ 2) * Ω₄ t ^ 2)
theorem derivCoeffsNGZetaN_def (Φ₁ Φ₂ Ω₄ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNGZetaN Φ₁ Φ₂ Ω₄ m t =
    fun i => (deriv (fun s => gamma14PerpGZetaN Φ₁ Φ₂ m s i) t * Ω₄ t -
      gamma14PerpGZetaN Φ₁ Φ₂ m t i * deriv Ω₄ t) / (2 * (1 + m ^ 2) * Ω₄ t ^ 2) := by rfl

private lemma diff_param_GZetaN {Φ₁ Φ₂ : ℝ → ℝ} {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    DifferentiableAt ℝ (paramFGZetaN Φ₁ Φ₂) t ∧ DifferentiableAt ℝ (paramGGZetaN Φ₁ Φ₂) t :=
  have h2s : 2 * Real.sinh (Φ₂ t) ≠ 0 := mul_ne_zero two_ne_zero hsinh
  have hsh := Real.differentiable_sinh.differentiableAt.comp t hΦ₂
  ⟨((Real.differentiable_sin.differentiableAt.comp t hΦ₁).fun_add
    (Real.differentiable_cosh.differentiableAt.comp t hΦ₂)).fun_div (hsh.const_mul 2) h2s,
   (Real.differentiable_cos.differentiableAt.comp t hΦ₁).fun_div (hsh.const_mul 2) h2s⟩

/-- Exact quotient-rule derivative of $N_{\gamma\zeta N}$. -/
theorem deriv_transversalNGZetaN {Φ₁ Φ₂ Ω₄ : ℝ → ℝ} {m t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hΩ : DifferentiableAt ℝ Ω₄ t) (hsinh : Real.sinh (Φ₂ t) ≠ 0) (hΩ0 : Ω₄ t ≠ 0) :
    deriv (transversalNGZetaN Φ₁ Φ₂ Ω₄ m) t = derivCoeffsNGZetaN Φ₁ Φ₂ Ω₄ m t :=
  have ⟨hf, hg⟩ := diff_param_GZetaN hΦ₁ hΦ₂ hsinh
  deriv_inv_scale_fin4 (by positivity) hΩ hΩ0 (diff_orthoNull14_coneCurve m hf hg)

/-- Repaired Eq. (3.49): $\langle \gamma_{14}^\perp, \gamma' \rangle = -2(1+m^2)\Omega_4$. -/
theorem innerE24_orthoNull14_deriv_GZetaN {Φ₁ Φ₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    innerE24 (gamma14PerpGZetaN Φ₁ Φ₂ m t)
        (deriv (coneCurveConstM (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m) t) =
      -2 * (1 + m ^ 2) * wronskianGZetaN Φ₁ Φ₂ t := by
  obtain ⟨hf, hg⟩ := diff_param_GZetaN hΦ₁ hΦ₂ hsinh
  rw [gamma14PerpGZetaN_def, innerE24_orthoNull14_deriv_coneCurveConstM m hf hg,
    wronskianGZetaN_def]

private lemma e42_GZetaN {Φ₁ Φ₂ : ℝ → ℝ} (m : ℝ) {t : ℝ} (hΦ₁ : DifferentiableAt ℝ Φ₁ t)
    (hΦ₂ : DifferentiableAt ℝ Φ₂ t) (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    PseudoEuclidean.e42Inner (PseudoEuclidean.orthoNull14
      (PseudoEuclidean.coneCurveConstM (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t))
      (deriv (PseudoEuclidean.coneCurveConstM (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m) t) =
      -2 * (1 + m ^ 2) * wronskianGZetaN Φ₁ Φ₂ t :=
  innerE24_orthoNull14_deriv_GZetaN m hΦ₁ hΦ₂ hsinh

/-- Equivalence between `transversalNGZetaN` (with $\Omega_4$) and `-transversalNOfParam`. -/
theorem transversalNGZetaN_eq_neg_transversalNOfParam {Φ₁ Φ₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    transversalNGZetaN Φ₁ Φ₂ (wronskianGZetaN Φ₁ Φ₂) m t =
      -transversalNOfParam (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t := by
  change transversalNGZetaN Φ₁ Φ₂ (wronskianGZetaN Φ₁ Φ₂) m t =
    -PseudoEuclidean.transversalNOfParam (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t
  rw [transversalNGZetaN_def, gamma14PerpGZetaN_def, PseudoEuclidean.transversalNOfParam_def,
    e42_GZetaN m hΦ₁ hΦ₂ hsinh, ← neg_smul, ← inv_neg, one_div]
  congr 1; ring_nf

/-- Equivalence between `transversalWGZetaN` (with $\Omega_4$) and `transversalWOfParam`. -/
theorem transversalWGZetaN_eq_transversalWOfParam {Φ₁ Φ₂ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ t) (hΦ₂ : DifferentiableAt ℝ Φ₂ t)
    (hsinh : Real.sinh (Φ₂ t) ≠ 0) :
    transversalWGZetaN Φ₁ Φ₂ (wronskianGZetaN Φ₁ Φ₂) m t =
      transversalWOfParam (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t := by
  change transversalWGZetaN Φ₁ Φ₂ (wronskianGZetaN Φ₁ Φ₂) m t =
    PseudoEuclidean.transversalWOfParam (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m t
  rw [transversalWGZetaN_def, PseudoEuclidean.transversalWOfParam_def, e42_GZetaN m hΦ₁ hΦ₂ hsinh,
    show (fun s => PseudoEuclidean.orthoNull14 (PseudoEuclidean.coneCurveConstM
      (paramFGZetaN Φ₁ Φ₂) (paramGGZetaN Φ₁ Φ₂) m s)) = gamma14PerpGZetaN Φ₁ Φ₂ m from rfl]
  congr 1; rw [← inv_neg, one_div]; congr 1; ring

/-! ### 2. The $\xi NW$-Smarandache Curve (Definition 6, Equations (3.52)–(3.61)) -/

/-- Exact $E_2^4$ quadratic norm of $\gamma_{\xi NW}(t)$: equals $\sinh(\Phi_3(t))$. -/
theorem innerE24_smarandacheXiNW_self (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheXiNW F Φ₃ t) (smarandacheXiNW F Φ₃ t) = Real.sinh (Φ₃ t) := by
  rw [smarandacheXiNW_eq_frameCombo, innerE24_frameCombo_self]
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

/-- $\gamma_{\xi NW}(t) \in \mathbb{Q}_2^3$ if and only if $\Phi_3(t) = 0$. -/
theorem isNullVec_smarandacheXiNW_iff (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    IsNullVec (smarandacheXiNW F Φ₃ t) ↔ Φ₃ t = 0 := by
  rw [isNullVec_iff, innerE24_smarandacheXiNW_self, Real.sinh_eq_zero]

/-- First-derivative frame coefficients $(a_1^5, a_2^5, a_3^5, a_4^5)$ in Eq. (3.53). -/
noncomputable def rawTangentCoeffsXiNW (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    Fin 4 → ℝ :=
  ![(F.κ₁ t * Real.sinh (Φ₃ t) + F.κ₂ t) / Real.sqrt 2,
    ((deriv Φ₃ t - F.κ₂ t) * Real.cosh (Φ₃ t) + F.h t * Real.sinh (Φ₃ t)) / Real.sqrt 2,
    -(F.h t + F.κ₁ t * Real.cosh (Φ₃ t)) / Real.sqrt 2,
    (deriv Φ₃ t * Real.sinh (Φ₃ t) - 1) / Real.sqrt 2]
theorem rawTangentCoeffsXiNW_def (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    rawTangentCoeffsXiNW F Φ₃ t =
      ![(F.κ₁ t * Real.sinh (Φ₃ t) + F.κ₂ t) / Real.sqrt 2,
        ((deriv Φ₃ t - F.κ₂ t) * Real.cosh (Φ₃ t) + F.h t * Real.sinh (Φ₃ t)) / Real.sqrt 2,
        -(F.h t + F.κ₁ t * Real.cosh (Φ₃ t)) / Real.sqrt 2,
        (deriv Φ₃ t * Real.sinh (Φ₃ t) - 1) / Real.sqrt 2] := by rfl

/-- Equation (3.53): derivative of $\gamma_{\xi NW}$ in the natural Frenet frame. -/
theorem deriv_smarandacheXiNW (F : NaturalFrenetFrame) {Φ₃ : ℝ → ℝ} {t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    deriv (smarandacheXiNW F Φ₃) t =
      F.frameCombo t (rawTangentCoeffsXiNW F Φ₃ t 0) (rawTangentCoeffsXiNW F Φ₃ t 1)
        (rawTangentCoeffsXiNW F Φ₃ t 2) (rawTangentCoeffsXiNW F Φ₃ t 3) := by
  have dsh : HasDerivAt (fun s => Real.sinh (Φ₃ s) / Real.sqrt 2)
      (Real.cosh (Φ₃ t) * deriv Φ₃ t / Real.sqrt 2) t :=
    ((Real.hasDerivAt_sinh (Φ₃ t)).comp t hΦ₃.hasDerivAt).div_const (Real.sqrt 2)
  have dch : HasDerivAt (fun s => Real.cosh (Φ₃ s) / Real.sqrt 2)
      (Real.sinh (Φ₃ t) * deriv Φ₃ t / Real.sqrt 2) t :=
    ((Real.hasDerivAt_cosh (Φ₃ t)).comp t hΦ₃.hasDerivAt).div_const (Real.sqrt 2)
  rw [show smarandacheXiNW F Φ₃ = fun s => F.frameCombo s 0 (Real.sinh (Φ₃ s) / Real.sqrt 2)
      (1 / Real.sqrt 2) (Real.cosh (Φ₃ s) / Real.sqrt 2) from
      funext (smarandacheXiNW_eq_frameCombo F Φ₃),
    F.deriv_frameCombo (differentiableAt_const 0) dsh.differentiableAt
      (differentiableAt_const _) dch.differentiableAt, deriv_const', deriv_const', dsh.deriv,
    dch.deriv]
  simp only [rawTangentCoeffsXiNW_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  congr 1 <;> ring

/-- Exact $E_2^4$ squared velocity norm $\langle \gamma_{\xi NW}', \gamma_{\xi NW}' \rangle$. -/
theorem innerE24_deriv_smarandacheXiNW_self (F : NaturalFrenetFrame) {Φ₃ : ℝ → ℝ} {t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    innerE24 (deriv (smarandacheXiNW F Φ₃) t) (deriv (smarandacheXiNW F Φ₃) t) =
      2 * (rawTangentCoeffsXiNW F Φ₃ t 0 * rawTangentCoeffsXiNW F Φ₃ t 3 +
        rawTangentCoeffsXiNW F Φ₃ t 1 * rawTangentCoeffsXiNW F Φ₃ t 2) := by
  rw [deriv_smarandacheXiNW F hΦ₃, innerE24_frameCombo_self]

/-- Radicand of the speed factor $M_5$ in Equation (3.54). -/
noncomputable def speedRadicandXiNW (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * (-(F.κ₁ t * Real.sinh (Φ₃ t) + F.κ₂ t) ^ 2 -
    ((deriv Φ₃ t - F.κ₂ t) * Real.cosh (Φ₃ t) + F.h t * Real.sinh (Φ₃ t)) ^ 2 +
    (F.h t + F.κ₁ t * Real.cosh (Φ₃ t)) ^ 2 + (deriv Φ₃ t * Real.sinh (Φ₃ t) - 1) ^ 2)
theorem speedRadicandXiNW_def (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    speedRadicandXiNW F Φ₃ t = 1 / 2 * (-(F.κ₁ t * Real.sinh (Φ₃ t) + F.κ₂ t) ^ 2 -
      ((deriv Φ₃ t - F.κ₂ t) * Real.cosh (Φ₃ t) + F.h t * Real.sinh (Φ₃ t)) ^ 2 +
      (F.h t + F.κ₁ t * Real.cosh (Φ₃ t)) ^ 2 + (deriv Φ₃ t * Real.sinh (Φ₃ t) - 1) ^ 2) := by rfl

/-- Equation (3.54): frame-coordinate speed factor $M_5$ for $\gamma_{\xi NW}$. -/
noncomputable def speedFactorXiNW (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandXiNW F Φ₃ t)
theorem speedFactorXiNW_def (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    speedFactorXiNW F Φ₃ t = Real.sqrt (speedRadicandXiNW F Φ₃ t) := by rfl

/-- Algebraic match between `frameCoordNormSq` of `rawTangentCoeffsXiNW` and $M_5^2$. -/
theorem frameCoordNormSq_XiNW_eq (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) :
    frameCoordNormSq (rawTangentCoeffsXiNW F Φ₃ t 0) (rawTangentCoeffsXiNW F Φ₃ t 1)
        (rawTangentCoeffsXiNW F Φ₃ t 2) (rawTangentCoeffsXiNW F Φ₃ t 3) =
      speedRadicandXiNW F Φ₃ t := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [frameCoordNormSq_apply, rawTangentCoeffsXiNW_def, speedRadicandXiNW_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, div_pow, hsq]
  ring

/-- Second-derivative frame coefficients $(c_1^5, c_2^5, c_3^5, c_4^5)$ in Eq. (3.52e)/(3.56). -/
noncomputable def accelCoeffsXiNW (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let a := fun s => rawTangentCoeffsXiNW F Φ₃ s
  let M := speedFactorXiNW F Φ₃ t; let dM := deriv (speedFactorXiNW F Φ₃) t
  ![-dM / M ^ 2 * a t 0 + (deriv (fun s => a s 0) t + a t 1 * F.κ₁ t + a t 2 * F.κ₂ t) / M,
    -dM / M ^ 2 * a t 1 + (a t 0 + deriv (fun s => a s 1) t + F.h t * a t 1 - F.κ₂ t * a t 3) / M,
    -dM / M ^ 2 * a t 2 + (deriv (fun s => a s 2) t - F.h t * a t 2 - F.κ₁ t * a t 3) / M,
    -dM / M ^ 2 * a t 3 + (deriv (fun s => a s 3) t - a t 2) / M]
theorem accelCoeffsXiNW_def (F : NaturalFrenetFrame) (Φ₃ : ℝ → ℝ) (t : ℝ) : accelCoeffsXiNW F Φ₃ t =
    let a := fun s => rawTangentCoeffsXiNW F Φ₃ s
    let M := speedFactorXiNW F Φ₃ t; let dM := deriv (speedFactorXiNW F Φ₃) t
    ![-dM / M ^ 2 * a t 0 + (deriv (fun s => a s 0) t + a t 1 * F.κ₁ t + a t 2 * F.κ₂ t) / M,
      -dM / M ^ 2 * a t 1 + (a t 0 + deriv (fun s => a s 1) t + F.h t * a t 1 - F.κ₂ t * a t 3) / M,
      -dM / M ^ 2 * a t 2 + (deriv (fun s => a s 2) t - F.h t * a t 2 - F.κ₁ t * a t 3) / M,
      -dM / M ^ 2 * a t 3 + (deriv (fun s => a s 3) t - a t 2) / M] := by rfl

/-- Equation (3.56): $t$-derivative of the normalized tangent vector $\xi_{\gamma_{\xi NW}}$
(without the outer $(M_5)^{-1}$ factor of Eq. (3.52e)). -/
theorem deriv_unitTangentXiNW (F : NaturalFrenetFrame) {Φ₃ : ℝ → ℝ} {t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) (hdΦ₃ : DifferentiableAt ℝ (deriv Φ₃) t)
    (hh : DifferentiableAt ℝ F.h t) (hk1 : DifferentiableAt ℝ F.κ₁ t)
    (hk2 : DifferentiableAt ℝ F.κ₂ t) (hpos : 0 < speedRadicandXiNW F Φ₃ t) :
    deriv (fun s => F.frameCombo s
        (rawTangentCoeffsXiNW F Φ₃ s 0 / speedFactorXiNW F Φ₃ s)
        (rawTangentCoeffsXiNW F Φ₃ s 1 / speedFactorXiNW F Φ₃ s)
        (rawTangentCoeffsXiNW F Φ₃ s 2 / speedFactorXiNW F Φ₃ s)
        (rawTangentCoeffsXiNW F Φ₃ s 3 / speedFactorXiNW F Φ₃ s)) t =
      F.frameCombo t (accelCoeffsXiNW F Φ₃ t 0) (accelCoeffsXiNW F Φ₃ t 1)
        (accelCoeffsXiNW F Φ₃ t 2) (accelCoeffsXiNW F Φ₃ t 3) := by
  have hsh := Real.differentiable_sinh.differentiableAt.comp t hΦ₃
  have hch := Real.differentiable_cosh.differentiableAt.comp t hΦ₃
  have ha0 : DifferentiableAt ℝ (fun s => rawTangentCoeffsXiNW F Φ₃ s 0) t :=
    ((hk1.fun_mul hsh).fun_add hk2).div_const _
  have ha1 : DifferentiableAt ℝ (fun s => rawTangentCoeffsXiNW F Φ₃ s 1) t :=
    (((hdΦ₃.fun_sub hk2).fun_mul hch).fun_add (hh.fun_mul hsh)).div_const _
  have ha2 : DifferentiableAt ℝ (fun s => rawTangentCoeffsXiNW F Φ₃ s 2) t :=
    (hh.fun_add (hk1.fun_mul hch)).fun_neg.div_const _
  have ha3 : DifferentiableAt ℝ (fun s => rawTangentCoeffsXiNW F Φ₃ s 3) t :=
    ((hdΦ₃.fun_mul hsh).sub_const 1).div_const _
  have hrad : DifferentiableAt ℝ (speedRadicandXiNW F Φ₃) t :=
    (((((hk1.fun_mul hsh).fun_add hk2).fun_pow 2).fun_neg.fun_sub
      ((((hdΦ₃.fun_sub hk2).fun_mul hch).fun_add (hh.fun_mul hsh)).fun_pow 2)).fun_add
      ((hh.fun_add (hk1.fun_mul hch)).fun_pow 2)).fun_add
      (((hdΦ₃.fun_mul hsh).sub_const 1).fun_pow 2) |>.const_mul _
  have hM : DifferentiableAt ℝ (speedFactorXiNW F Φ₃) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorXiNW F Φ₃ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  rw [show (fun s => F.frameCombo s
      (rawTangentCoeffsXiNW F Φ₃ s 0 / speedFactorXiNW F Φ₃ s)
      (rawTangentCoeffsXiNW F Φ₃ s 1 / speedFactorXiNW F Φ₃ s)
      (rawTangentCoeffsXiNW F Φ₃ s 2 / speedFactorXiNW F Φ₃ s)
      (rawTangentCoeffsXiNW F Φ₃ s 3 / speedFactorXiNW F Φ₃ s)) =
      fun s => (speedFactorXiNW F Φ₃ s)⁻¹ • F.frameCombo s
        (rawTangentCoeffsXiNW F Φ₃ s 0) (rawTangentCoeffsXiNW F Φ₃ s 1)
        (rawTangentCoeffsXiNW F Φ₃ s 2) (rawTangentCoeffsXiNW F Φ₃ s 3) by
      funext s; ext i; simp [div_eq_inv_mul]; ring,
    F.deriv_normalized_frameCombo hM hM0 ha0 ha1 ha2 ha3]
  ext i
  simp only [accelCoeffsXiNW_def, PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_apply,
    Pi.smul_apply, smul_eq_mul, inv_eq_one_div, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hM0]; ring

/-- Cone coordinate parameter $f = \frac{1}{2\sqrt{2}}$ for $\gamma_{\xi NW}$ (Eq. (3.57)). -/
noncomputable def paramFXiNW (_ : ℝ) : ℝ := 1 / (2 * Real.sqrt 2)
theorem paramFXiNW_def (t : ℝ) : paramFXiNW t = 1 / (2 * Real.sqrt 2) := by rfl

/-- Cone coordinate parameter $g$ for $\gamma_{\xi NW}$ (Eq. (3.57)). -/
noncomputable def paramGXiNW (Φ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)) / (2 * Real.sqrt 2)
theorem paramGXiNW_def (Φ₃ : ℝ → ℝ) (t : ℝ) :
    paramGXiNW Φ₃ t = (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)) / (2 * Real.sqrt 2) := by rfl

/-- Wronskian $\Omega_5 = f g' - f' g$ for $\gamma_{\xi NW}$ (Eq. (3.57)). -/
noncomputable def wronskianXiNW (Φ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramFXiNW t * deriv (paramGXiNW Φ₃) t - deriv paramFXiNW t * paramGXiNW Φ₃ t
theorem wronskianXiNW_def (Φ₃ : ℝ → ℝ) (t : ℝ) : wronskianXiNW Φ₃ t =
    paramFXiNW t * deriv (paramGXiNW Φ₃) t - deriv paramFXiNW t * paramGXiNW Φ₃ t := by rfl

private lemma paramGXiNW_hasDeriv {Φ₃ : ℝ → ℝ} {t : ℝ} (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    HasDerivAt (paramGXiNW Φ₃) ((Real.cosh (Φ₃ t) * deriv Φ₃ t +
      Real.sinh (Φ₃ t) * deriv Φ₃ t) / (2 * Real.sqrt 2)) t :=
  (((Real.hasDerivAt_sinh (Φ₃ t)).comp t hΦ₃.hasDerivAt).fun_add
    ((Real.hasDerivAt_cosh (Φ₃ t)).comp t hΦ₃.hasDerivAt)).div_const (2 * Real.sqrt 2)

/-- Equation (3.57): $\Omega_5 = \frac{\Phi_3'}{8}(\sinh\Phi_3 + \cosh\Phi_3)$. -/
theorem wronskianXiNW_eq {Φ₃ : ℝ → ℝ} {t : ℝ} (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    wronskianXiNW Φ₃ t = deriv Φ₃ t / 8 * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)) := by
  have dg := paramGXiNW_hasDeriv hΦ₃
  rw [wronskianXiNW_def, show paramFXiNW = fun _ => 1 / (2 * Real.sqrt 2) from rfl,
    deriv_const', zero_mul, sub_zero, dg.deriv]
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Repaired orthogonal null field $\gamma_{14}^\perp$ for $\gamma_{\xi NW}$. -/
noncomputable def gamma14PerpXiNW (Φ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  PseudoEuclidean.orthoNull14 (PseudoEuclidean.coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m t)
theorem gamma14PerpXiNW_def (Φ₃ : ℝ → ℝ) (m t : ℝ) : gamma14PerpXiNW Φ₃ m t =
    PseudoEuclidean.orthoNull14
      (PseudoEuclidean.coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m t) := by rfl

/-- Derivative $\gamma_{14}^{\prime\perp}$ for $\gamma_{\xi NW}$ (Section 3, Curve 5). -/
theorem deriv_gamma14PerpXiNW {Φ₃ : ℝ → ℝ} {m t : ℝ} (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    deriv (gamma14PerpXiNW Φ₃ m) t = (deriv Φ₃ t / (2 * Real.sqrt 2)) •
      ![Real.cosh (Φ₃ t) + Real.sinh (Φ₃ t), -m * (Real.cosh (Φ₃ t) + Real.sinh (Φ₃ t)),
        -(Real.cosh (Φ₃ t) + Real.sinh (Φ₃ t)), -m * (Real.cosh (Φ₃ t) + Real.sinh (Φ₃ t))] := by
  have df : DifferentiableAt ℝ paramFXiNW t := differentiableAt_const _
  have dg := paramGXiNW_hasDeriv hΦ₃
  rw [show gamma14PerpXiNW Φ₃ m =
      fun s => orthoNull14 (coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m s) from rfl,
    deriv_orthoNull14 (diff_coneCurveConstM m df dg.differentiableAt),
    deriv_coneCurveConstM m df dg.differentiableAt, orthoNull14_coneCurveConstM,
    show paramFXiNW = fun _ => 1 / (2 * Real.sqrt 2) from rfl, deriv_const', dg.deriv]
  ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> dsimp <;> ring

/-- Equation (3.60): transversal field $N_{\xi NW}$. -/
noncomputable def transversalNXiNW (Φ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (4 / ((1 + m ^ 2) * deriv Φ₃ t * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)))) •
    gamma14PerpXiNW Φ₃ m t
theorem transversalNXiNW_def (Φ₃ : ℝ → ℝ) (m t : ℝ) : transversalNXiNW Φ₃ m t =
    (4 / ((1 + m ^ 2) * deriv Φ₃ t * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)))) •
      gamma14PerpXiNW Φ₃ m t := by rfl

/-- Equation (3.61): transversal field $W_{\xi NW}$. -/
noncomputable def transversalWXiNW (Φ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  (-4 / ((1 + m ^ 2) * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)) * deriv Φ₃ t)) •
    deriv (gamma14PerpXiNW Φ₃ m) t
theorem transversalWXiNW_def (Φ₃ : ℝ → ℝ) (m t : ℝ) : transversalWXiNW Φ₃ m t =
    (-4 / ((1 + m ^ 2) * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)) * deriv Φ₃ t)) •
      deriv (gamma14PerpXiNW Φ₃ m) t := by rfl

/-- Derivative coefficients of $N_{\xi NW}$. -/
noncomputable def derivCoeffsNXiNW (Φ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let d1 := deriv Φ₃ t; let d2 := deriv (deriv Φ₃) t
  let e := Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)
  (Real.sqrt 2 / (1 + m ^ 2)) •
    ![-d2 / d1 ^ 2 + m * (d2 + d1 ^ 2) / (d1 ^ 2 * e),
      (d2 + d1 ^ 2) / (d1 ^ 2 * e) + m * d2 / d1 ^ 2,
      d2 / d1 ^ 2 + m * (d2 + d1 ^ 2) / (d1 ^ 2 * e),
      -(d2 + d1 ^ 2) / (d1 ^ 2 * e) + m * d2 / d1 ^ 2]
theorem derivCoeffsNXiNW_def (Φ₃ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNXiNW Φ₃ m t =
    let d1 := deriv Φ₃ t; let d2 := deriv (deriv Φ₃) t
    let e := Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)
    (Real.sqrt 2 / (1 + m ^ 2)) •
      ![-d2 / d1 ^ 2 + m * (d2 + d1 ^ 2) / (d1 ^ 2 * e),
        (d2 + d1 ^ 2) / (d1 ^ 2 * e) + m * d2 / d1 ^ 2,
        d2 / d1 ^ 2 + m * (d2 + d1 ^ 2) / (d1 ^ 2 * e),
        -(d2 + d1 ^ 2) / (d1 ^ 2 * e) + m * d2 / d1 ^ 2] := by rfl

/-- Exact derivative of $N_{\xi NW}$ when $\Phi_3'(t) \neq 0$. -/
theorem deriv_transversalNXiNW {Φ₃ : ℝ → ℝ} {m t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) (hdΦ₃ : DifferentiableAt ℝ (deriv Φ₃) t)
    (hd0 : deriv Φ₃ t ≠ 0) :
    deriv (transversalNXiNW Φ₃ m) t = derivCoeffsNXiNW Φ₃ m t := by
  have hm : 1 + m ^ 2 ≠ 0 := by positivity
  have he : Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t) ≠ 0 := sinh_add_cosh_ne_zero (Φ₃ t)
  let Ω : ℝ → ℝ := fun s => deriv Φ₃ s * (Real.sinh (Φ₃ s) + Real.cosh (Φ₃ s))
  have dsh : HasDerivAt (fun s => Real.sinh (Φ₃ s)) (Real.cosh (Φ₃ t) * deriv Φ₃ t) t :=
    (Real.hasDerivAt_sinh (Φ₃ t)).comp t hΦ₃.hasDerivAt
  have dch : HasDerivAt (fun s => Real.cosh (Φ₃ s)) (Real.sinh (Φ₃ t) * deriv Φ₃ t) t :=
    (Real.hasDerivAt_cosh (Φ₃ t)).comp t hΦ₃.hasDerivAt
  have hΩ := hdΦ₃.hasDerivAt.fun_mul (dsh.fun_add dch)
  have df : DifferentiableAt ℝ paramFXiNW t := differentiableAt_const _
  have hh : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => gamma14PerpXiNW Φ₃ m s i) t :=
    diff_orthoNull14_coneCurve m df (paramGXiNW_hasDeriv hΦ₃).differentiableAt
  rw [show transversalNXiNW Φ₃ m = fun s =>
      (1 / (((1 + m ^ 2) / 4) * Ω s)) • gamma14PerpXiNW Φ₃ m s by
      funext s; simp only [transversalNXiNW_def, Ω]; congr 1; field_simp,
    deriv_inv_scale_fin4 (by positivity) hΩ.differentiableAt (mul_ne_zero hd0 he) hh]
  have hcomp : ∀ i : Fin 4, deriv (fun s => gamma14PerpXiNW Φ₃ m s i) t =
      deriv (gamma14PerpXiNW Φ₃ m) t i := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
      i).hasFDerivAt.comp_hasDerivAt t (differentiableAt_pi.mpr hh).hasDerivAt).deriv
  ext i
  rw [hcomp i, deriv_gamma14PerpXiNW hΦ₃, gamma14PerpXiNW_def,
    PseudoEuclidean.orthoNull14_coneCurveConstM, show deriv Ω t = _ from hΩ.deriv]
  fin_cases i <;>
    simp only [derivCoeffsNXiNW_def, paramFXiNW_def, paramGXiNW_def, Pi.smul_apply, smul_eq_mul] <;>
    dsimp <;> (field_simp [hm, hd0, he]; rw [Real.sq_sqrt (by norm_num)]) <;> ring

/-- Repaired inner product $\langle \gamma_{14}^\perp, \gamma' \rangle = -2(1+m^2)\Omega_5$. -/
theorem innerE24_orthoNull14_deriv_XiNW {Φ₃ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    innerE24 (gamma14PerpXiNW Φ₃ m t)
        (deriv (coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m) t) =
      -2 * (1 + m ^ 2) * wronskianXiNW Φ₃ t := by
  have df : DifferentiableAt ℝ paramFXiNW t := differentiableAt_const _
  rw [gamma14PerpXiNW_def, innerE24_orthoNull14_deriv_coneCurveConstM m df
    (paramGXiNW_hasDeriv hΦ₃).differentiableAt, wronskianXiNW_def]

private lemma e42_XiNW {Φ₃ : ℝ → ℝ} (m : ℝ) {t : ℝ} (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    PseudoEuclidean.e42Inner (PseudoEuclidean.orthoNull14
      (PseudoEuclidean.coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m t))
      (deriv (PseudoEuclidean.coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m) t) =
      -2 * (1 + m ^ 2) * (deriv Φ₃ t / 8 * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t))) := by
  have h := innerE24_orthoNull14_deriv_XiNW m hΦ₃
  rwa [gamma14PerpXiNW_def, wronskianXiNW_eq hΦ₃] at h

/-- Equivalence between `transversalNXiNW` and `-transversalNOfParam` on $(f_5, g_5)$. -/
theorem transversalNXiNW_eq_neg_transversalNOfParam {Φ₃ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    transversalNXiNW Φ₃ m t = -transversalNOfParam paramFXiNW (paramGXiNW Φ₃) m t := by
  change transversalNXiNW Φ₃ m t =
    -PseudoEuclidean.transversalNOfParam paramFXiNW (paramGXiNW Φ₃) m t
  rw [transversalNXiNW_def, gamma14PerpXiNW_def, PseudoEuclidean.transversalNOfParam_def,
    e42_XiNW m hΦ₃, ← neg_smul, ← inv_neg, show -(-2 * (1 + m ^ 2) * (deriv Φ₃ t / 8 *
      (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)))) =
      ((1 + m ^ 2) * deriv Φ₃ t * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t))) / 4 by ring, inv_div]

/-- Equivalence between `transversalWXiNW` and `-transversalWOfParam` on $(f_5, g_5)$. -/
theorem transversalWXiNW_eq_neg_transversalWOfParam {Φ₃ : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hΦ₃ : DifferentiableAt ℝ Φ₃ t) :
    transversalWXiNW Φ₃ m t = -transversalWOfParam paramFXiNW (paramGXiNW Φ₃) m t := by
  change transversalWXiNW Φ₃ m t =
    -PseudoEuclidean.transversalWOfParam paramFXiNW (paramGXiNW Φ₃) m t
  rw [transversalWXiNW_def, PseudoEuclidean.transversalWOfParam_def, e42_XiNW m hΦ₃, show (fun s =>
    PseudoEuclidean.orthoNull14 (PseudoEuclidean.coneCurveConstM paramFXiNW (paramGXiNW Φ₃) m s)) =
    gamma14PerpXiNW Φ₃ m from rfl, ← neg_smul, neg_neg, show -2 * (1 + m ^ 2) *
      (deriv Φ₃ t / 8 * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t))) =
      ((1 + m ^ 2) * (Real.sinh (Φ₃ t) + Real.cosh (Φ₃ t)) * deriv Φ₃ t) / (-4) by ring, inv_div]

end Papers.arxiv_2512_22204

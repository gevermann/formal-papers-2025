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
# Two-Vector Smarandache Curves ($\gamma W$, $\xi N$, and $WN$) on Null Curves in $\mathbb{Q}_2^3$

Formalizes Section 3 (Definitions 2–4, Equations (3.12)–(3.39)) of Fatma Almaz and Bilal
Tekyoldaş, *Smarandache curves and their properties on null curves in lightlike cone space
$\mathbb{Q}_{2}^{3}$* (`arXiv:2512.22204v2`): $E_2^4$ norms, Frenet velocities, speed factors,
normalized tangent and acceleration coefficients, cone parametrizations, and transversal frames.

## Formalization Notes

- **Source repairs**: includes $(M_2'/M_2^3)\cosh\psi_2$ in `accelCoeffsXiN` ($n_4^2$ of Eq.
  (3.24f)).
- **Refutations**: printed curvature claims in Theorems 1–3 conflate `frameCoordNormSq`
  with the $E_2^4$ metric and Frenet coordinates with standard $E_2^4$ coordinates; refuted in
  `Papers/arxiv_2512_22204/Counterexamples.lean` and documented in `README.md`.
-/

public section

namespace Papers.arxiv_2512_22204

private lemma differentiableAt_coneCurveConstM {f g : ℝ → ℝ} (m : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (coneCurveConstM f g m) t := by
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · convert hf.add (hg.const_mul m) using 1; funext x; simp
  · convert hg.sub (hf.const_mul m) using 1; funext x; simp
  · convert hf.sub (hg.const_mul m) using 1; funext x; simp
  · convert hg.add (hf.const_mul m) using 1; funext x; simp
private lemma transversalN_of_half_param (f g : ℝ → ℝ) {ψ : ℝ → ℝ} {m t : ℝ} (s a c₀ c₁ : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (ha : a ≠ 0)
    (hd0 : deriv ψ t ≠ 0) (hs : s = 1 / (a * (1 + m ^ 2) * deriv ψ t))
    (hΩ : f t * deriv g t - deriv f t * g t = a * deriv ψ t / 4)
    (hf2 : 2 * f t = c₀) (hg2 : 2 * g t = c₁) :
    s • ![c₁ - m * c₀, -c₀ - m * c₁, -c₁ - m * c₀, c₀ - m * c₁] =
      -transversalNOfParam f g m t := by
  have hm : 1 + m ^ 2 ≠ 0 := by positivity
  change s • ![c₁ - m * c₀, -c₀ - m * c₁, -c₁ - m * c₀, c₀ - m * c₁] =
    -PseudoEuclidean.transversalNOfParam f g m t
  subst hs
  rw [PseudoEuclidean.transversalNOfParam_def,
    PseudoEuclidean.e42Inner_orthoNull14_deriv_coneCurveConstM m hf hg,
    PseudoEuclidean.orthoNull14_coneCurveConstM, hΩ, ← hf2, ← hg2]
  ext i; fin_cases i <;> simp <;> field_simp [ha, hm, hd0] <;> ring
private lemma transversalW_of_half_param (f g : ℝ → ℝ) {ψ : ℝ → ℝ} {m t df dg : ℝ} (s a c₀ c₁ : ℝ)
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) (ha : a ≠ 0)
    (hd0 : deriv ψ t ≠ 0) (hs : s = -1 / (a * (1 + m ^ 2)))
    (hΩ : f t * deriv g t - deriv f t * g t = a * deriv ψ t / 4)
    (hdf : 2 * df / deriv ψ t = c₀) (hdg : 2 * dg / deriv ψ t = c₁) :
    s • ![c₁ - m * c₀, -c₀ - m * c₁, -c₁ - m * c₀, c₀ - m * c₁] =
      -transversalWOfParam f g m t := by
  have hm : 1 + m ^ 2 ≠ 0 := by positivity
  change s • ![c₁ - m * c₀, -c₀ - m * c₁, -c₁ - m * c₀, c₀ - m * c₁] =
    -PseudoEuclidean.transversalWOfParam f g m t
  subst hs
  rw [PseudoEuclidean.transversalWOfParam_def,
    PseudoEuclidean.deriv_orthoNull14
      (differentiableAt_coneCurveConstM m hf.differentiableAt hg.differentiableAt),
    PseudoEuclidean.e42Inner_orthoNull14_deriv_coneCurveConstM m hf.differentiableAt
      hg.differentiableAt,
    PseudoEuclidean.deriv_coneCurveConstM m hf.differentiableAt hg.differentiableAt,
    PseudoEuclidean.orthoNull14_coneCurveConstM, hΩ, hf.deriv, hg.deriv, ← hdf, ← hdg]
  ext i; fin_cases i <;> simp <;> field_simp [ha, hm, hd0] <;> ring
private lemma deriv_inv_quad_vec4 {ψ g₀ g₁ g₂ g₃ : ℝ → ℝ} {g₀' g₁' g₂' g₃' : ℝ}
    (a m t : ℝ) (hdψ : DifferentiableAt ℝ (deriv ψ) t) (hd0 : deriv ψ t ≠ 0)
    (h₀ : HasDerivAt g₀ g₀' t) (h₁ : HasDerivAt g₁ g₁' t)
    (h₂ : HasDerivAt g₂ g₂' t) (h₃ : HasDerivAt g₃ g₃' t) :
    deriv (fun s => (a / ((1 + m ^ 2) * deriv ψ s)) • ![g₀ s, g₁ s, g₂ s, g₃ s]) t =
      let d2 := deriv (deriv ψ) t / deriv ψ t ^ 2
      ![(a / (1 + m ^ 2)) * (-d2 * g₀ t + g₀' / deriv ψ t),
        (a / (1 + m ^ 2)) * (-d2 * g₁ t + g₁' / deriv ψ t),
        (a / (1 + m ^ 2)) * (-d2 * g₂ t + g₂' / deriv ψ t),
        (a / (1 + m ^ 2)) * (-d2 * g₃ t + g₃' / deriv ψ t)] := by
  have hm : 1 + m ^ 2 ≠ 0 := by positivity
  have hsc : HasDerivAt (fun s => a / ((1 + m ^ 2) * deriv ψ s))
      (-(a * (1 + m ^ 2) * deriv (deriv ψ) t) / ((1 + m ^ 2) * deriv ψ t) ^ 2) t := by
    convert (hasDerivAt_const t a).div ((hdψ.hasDerivAt).const_mul (1 + m ^ 2))
      (mul_ne_zero hm hd0) using 1; ring
  refine deriv_fin4 fun i => ?_
  fin_cases i <;> dsimp <;> [convert hsc.mul h₀ using 1; convert hsc.mul h₁ using 1;
    convert hsc.mul h₂ using 1; convert hsc.mul h₃ using 1] <;> field_simp [hm, hd0]
private lemma frameCombo_div_eq_inv_smul (F : NaturalFrenetFrame) (s a₀ a₁ a₂ a₃ M : ℝ) :
    F.frameCombo s (a₀ / M) (a₁ / M) (a₂ / M) (a₃ / M) = M⁻¹ • F.frameCombo s a₀ a₁ a₂ a₃ := by
  ext i; simp [div_eq_inv_mul]; ring
private lemma smul_frameCombo (F : NaturalFrenetFrame) (c t a₁ a₂ a₃ a₄ : ℝ) :
    c • F.frameCombo t a₁ a₂ a₃ a₄ = F.frameCombo t (c * a₁) (c * a₂) (c * a₃) (c * a₄) := by
  ext i; simp only [PseudoEuclidean.LightlikeConeNullFrenetFrame.frameCombo_apply,
    Pi.smul_apply, smul_eq_mul]; ring
private lemma frameCombo_congr {F : NaturalFrenetFrame} {t a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) :
    F.frameCombo t a₀ a₁ a₂ a₃ = F.frameCombo t b₀ b₁ b₂ b₃ := by rw [h₀, h₁, h₂, h₃]
private lemma hasDerivAt_half_sinh {ψ : ℝ → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t) :
    HasDerivAt (fun s => Real.sinh (ψ s) / 2) (Real.cosh (ψ t) * deriv ψ t / 2) t :=
  ((Real.hasDerivAt_sinh (ψ t)).comp t hψ.hasDerivAt).div_const 2
private lemma hasDerivAt_half_cosh {ψ : ℝ → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t) :
    HasDerivAt (fun s => Real.cosh (ψ s) / 2) (Real.sinh (ψ t) * deriv ψ t / 2) t :=
  ((Real.hasDerivAt_cosh (ψ t)).comp t hψ.hasDerivAt).div_const 2
private lemma hasDerivAt_half_sin {ψ : ℝ → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t) :
    HasDerivAt (fun s => Real.sin (ψ s) / 2) (Real.cos (ψ t) * deriv ψ t / 2) t :=
  ((Real.hasDerivAt_sin (ψ t)).comp t hψ.hasDerivAt).div_const 2
private lemma hasDerivAt_half_cos {ψ : ℝ → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t) :
    HasDerivAt (fun s => Real.cos (ψ s) / 2) (-Real.sin (ψ t) * deriv ψ t / 2) t :=
  ((Real.hasDerivAt_cos (ψ t)).comp t hψ.hasDerivAt).div_const 2
private lemma wronskian_of_half_deriv {f g : ℝ → ℝ} {df dg : ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    f t * deriv g t - deriv f t * g t = f t * dg - df * g t := by rw [hf.deriv, hg.deriv]

/-! ### 1. The $\gamma W$-Smarandache Curve (Definition 2, Equations (3.12)–(3.23)) -/

/-- Exact $E_2^4$ quadratic norm of $\gamma_{\gamma W}(t)$: equals $\sinh(2\psi_1(t))$. -/
theorem innerE24_smarandacheGW_self (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheGW F ψ₁ t) (smarandacheGW F ψ₁ t) = Real.sinh (2 * ψ₁ t) := by
  rw [smarandacheGW_eq_frameCombo, innerE24_frameCombo_self, Real.sinh_two_mul]; ring
/-- $\gamma_{\gamma W}(t)$ lies on $\mathbb{Q}_2^3$ if and only if $\psi_1(t) = 0$. -/
theorem isNullVec_smarandacheGW_iff (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    IsNullVec (smarandacheGW F ψ₁ t) ↔ ψ₁ t = 0 := by
  rw [isNullVec_iff, innerE24_smarandacheGW_self, Real.sinh_eq_zero]; norm_num
/-- Equation (3.13): derivative of $\gamma_{\gamma W}$ in the natural Frenet frame. -/
theorem deriv_smarandacheGW (F : NaturalFrenetFrame) {ψ₁ : ℝ → ℝ} {t : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ t) :
    deriv (smarandacheGW F ψ₁) t = F.frameCombo t (deriv ψ₁ t * Real.cosh (ψ₁ t))
      (Real.sinh (ψ₁ t) - F.κ₂ t * Real.cosh (ψ₁ t)) (-F.κ₁ t * Real.cosh (ψ₁ t))
      (deriv ψ₁ t * Real.sinh (ψ₁ t)) := by
  have dsh : HasDerivAt (fun s => Real.sinh (ψ₁ s)) (Real.cosh (ψ₁ t) * deriv ψ₁ t) t :=
    (Real.hasDerivAt_sinh (ψ₁ t)).comp t hψ₁.hasDerivAt
  have dch : HasDerivAt (fun s => Real.cosh (ψ₁ s)) (Real.sinh (ψ₁ t) * deriv ψ₁ t) t :=
    (Real.hasDerivAt_cosh (ψ₁ t)).comp t hψ₁.hasDerivAt
  rw [show smarandacheGW F ψ₁ = _ from funext (smarandacheGW_eq_frameCombo F ψ₁),
    F.deriv_frameCombo dsh.differentiableAt (differentiableAt_const 0)
      (differentiableAt_const 0) dch.differentiableAt, dsh.deriv, dch.deriv, deriv_const']
  congr 1 <;> ring
/-- Exact $E_2^4$ squared velocity norm $\langle \gamma_{\gamma W}', \gamma_{\gamma W}' \rangle$. -/
theorem innerE24_deriv_smarandacheGW_self (F : NaturalFrenetFrame) {ψ₁ : ℝ → ℝ} {t : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ t) :
    innerE24 (deriv (smarandacheGW F ψ₁) t) (deriv (smarandacheGW F ψ₁) t) =
      (deriv ψ₁ t) ^ 2 * Real.sinh (2 * ψ₁ t) - F.κ₁ t * Real.sinh (2 * ψ₁ t) +
        2 * F.κ₁ t * F.κ₂ t * Real.cosh (ψ₁ t) ^ 2 := by
  rw [deriv_smarandacheGW F hψ₁, innerE24_frameCombo_self, Real.sinh_two_mul]; ring
/-- Equation (3.14): radicand and frame-coordinate speed factor $M_1$ for $\gamma_{\gamma W}$. -/
noncomputable def speedRadicandGW (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv ψ₁ t) ^ 2 + (F.κ₁ t ^ 2 - F.κ₂ t ^ 2) * Real.cosh (ψ₁ t) ^ 2 -
    Real.sinh (ψ₁ t) ^ 2 + F.κ₂ t * Real.sinh (2 * ψ₁ t)
theorem speedRadicandGW_def (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    speedRadicandGW F ψ₁ t = -(deriv ψ₁ t) ^ 2 + (F.κ₁ t ^ 2 - F.κ₂ t ^ 2) *
      Real.cosh (ψ₁ t) ^ 2 - Real.sinh (ψ₁ t) ^ 2 + F.κ₂ t * Real.sinh (2 * ψ₁ t) := by rfl
/-- Frame-coordinate speed factor $M_1$ for $\gamma_{\gamma W}$ (Equation (3.14)). -/
noncomputable def speedFactorGW (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandGW F ψ₁ t)
theorem speedFactorGW_def (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    speedFactorGW F ψ₁ t = Real.sqrt (speedRadicandGW F ψ₁ t) := by rfl
/-- Algebraic match between `frameCoordNormSq` of the Eq. (3.13) coefficients and $M_1^2$. -/
theorem frameCoordNormSq_GW_eq (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    frameCoordNormSq (deriv ψ₁ t * Real.cosh (ψ₁ t))
        (Real.sinh (ψ₁ t) - F.κ₂ t * Real.cosh (ψ₁ t)) (-F.κ₁ t * Real.cosh (ψ₁ t))
        (deriv ψ₁ t * Real.sinh (ψ₁ t)) = speedRadicandGW F ψ₁ t := by
  simp only [frameCoordNormSq_apply, speedRadicandGW_def, Real.sinh_two_mul]
  linear_combination -(deriv ψ₁ t) ^ 2 * Real.cosh_sq_sub_sinh_sq (ψ₁ t)
/-- Normalized tangent coefficients $(a_1^1, a_2^1, a_3^1, a_4^1)$ in Equation (3.15). -/
noncomputable def tangentCoeffsGW (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let M := speedFactorGW F ψ₁ t
  ![deriv ψ₁ t * Real.cosh (ψ₁ t) / M, (Real.sinh (ψ₁ t) - F.κ₂ t * Real.cosh (ψ₁ t)) / M,
    -F.κ₁ t * Real.cosh (ψ₁ t) / M, deriv ψ₁ t * Real.sinh (ψ₁ t) / M]
theorem tangentCoeffsGW_def (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    tangentCoeffsGW F ψ₁ t = let M := speedFactorGW F ψ₁ t
      ![deriv ψ₁ t * Real.cosh (ψ₁ t) / M, (Real.sinh (ψ₁ t) - F.κ₂ t * Real.cosh (ψ₁ t)) / M,
        -F.κ₁ t * Real.cosh (ψ₁ t) / M, deriv ψ₁ t * Real.sinh (ψ₁ t) / M] := by rfl
/-- Second-derivative frame coefficients $(b_1^1, b_2^1, b_3^1, b_4^1)$ in Equation (3.16). -/
noncomputable def accelCoeffsGW (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let a := fun s => tangentCoeffsGW F ψ₁ s; let M := speedFactorGW F ψ₁ t
  ![(deriv (fun s => a s 0) t + a t 1 * F.κ₁ t + F.κ₂ t * a t 2) / M,
    (deriv (fun s => a s 1) t + a t 0 + a t 1 * F.h t - F.κ₂ t * a t 3) / M,
    (deriv (fun s => a s 2) t - a t 2 * F.h t - F.κ₁ t * a t 3) / M,
    (-a t 2 + deriv (fun s => a s 3) t) / M]
theorem accelCoeffsGW_def (F : NaturalFrenetFrame) (ψ₁ : ℝ → ℝ) (t : ℝ) :
    accelCoeffsGW F ψ₁ t = let a := fun s => tangentCoeffsGW F ψ₁ s
      let M := speedFactorGW F ψ₁ t
      ![(deriv (fun s => a s 0) t + a t 1 * F.κ₁ t + F.κ₂ t * a t 2) / M,
        (deriv (fun s => a s 1) t + a t 0 + a t 1 * F.h t - F.κ₂ t * a t 3) / M,
        (deriv (fun s => a s 2) t - a t 2 * F.h t - F.κ₁ t * a t 3) / M,
        (-a t 2 + deriv (fun s => a s 3) t) / M] := by rfl
/-- Equation (3.16): derivative of $\xi_{\gamma_{\gamma W}} = \sum_{i=1}^4 a_i^1 E_i$ scaled by
$1/M_1$. -/
theorem deriv_unitTangentGW (F : NaturalFrenetFrame) {ψ₁ : ℝ → ℝ} {t : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ t) (hdψ₁ : DifferentiableAt ℝ (deriv ψ₁) t)
    (hk1 : DifferentiableAt ℝ F.κ₁ t) (hk2 : DifferentiableAt ℝ F.κ₂ t)
    (hpos : 0 < speedRadicandGW F ψ₁ t) :
    (speedFactorGW F ψ₁ t)⁻¹ •
      deriv (fun s => F.frameCombo s (tangentCoeffsGW F ψ₁ s 0) (tangentCoeffsGW F ψ₁ s 1)
        (tangentCoeffsGW F ψ₁ s 2) (tangentCoeffsGW F ψ₁ s 3)) t =
      F.frameCombo t (accelCoeffsGW F ψ₁ t 0) (accelCoeffsGW F ψ₁ t 1)
        (accelCoeffsGW F ψ₁ t 2) (accelCoeffsGW F ψ₁ t 3) := by
  have hsh := Real.differentiable_sinh.differentiableAt.comp t hψ₁
  have hch := Real.differentiable_cosh.differentiableAt.comp t hψ₁
  have hsh2 := Real.differentiable_sinh.differentiableAt.comp t (hψ₁.const_mul 2)
  have hrad : DifferentiableAt ℝ (speedRadicandGW F ψ₁) t :=
    (((hdψ₁.pow 2).neg.add (((hk1.pow 2).sub (hk2.pow 2)).mul (hch.pow 2))).sub
      (hsh.pow 2)).add (hk2.mul hsh2)
  have hM : DifferentiableAt ℝ (speedFactorGW F ψ₁) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorGW F ψ₁ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have ha : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => tangentCoeffsGW F ψ₁ s i) t := fun i => by
    fin_cases i <;> simp only [tangentCoeffsGW_def] <;> dsimp
    · exact (hdψ₁.mul hch).div hM hM0
    · exact (hsh.sub (hk2.mul hch)).div hM hM0
    · exact (hk1.neg.mul hch).div hM hM0
    · exact (hdψ₁.mul hsh).div hM hM0
  rw [F.deriv_frameCombo (ha 0) (ha 1) (ha 2) (ha 3), smul_frameCombo]
  refine frameCombo_congr ?_ ?_ ?_ ?_ <;> simp only [accelCoeffsGW_def] <;> dsimp <;> ring

/-- Cone coordinate parameter $f = \frac{1}{2}\sinh\psi_1$ for $\gamma_{\gamma W}$. -/
noncomputable def paramFGW (ψ₁ : ℝ → ℝ) (t : ℝ) : ℝ := Real.sinh (ψ₁ t) / 2
theorem paramFGW_def (ψ₁ : ℝ → ℝ) (t : ℝ) : paramFGW ψ₁ t = Real.sinh (ψ₁ t) / 2 := by rfl
/-- Cone coordinate parameter $g = \frac{1}{2}\cosh\psi_1$ for $\gamma_{\gamma W}$. -/
noncomputable def paramGGW (ψ₁ : ℝ → ℝ) (t : ℝ) : ℝ := Real.cosh (ψ₁ t) / 2
theorem paramGGW_def (ψ₁ : ℝ → ℝ) (t : ℝ) : paramGGW ψ₁ t = Real.cosh (ψ₁ t) / 2 := by rfl
/-- Wronskian $\Omega_1 = f g' - f' g$ for $\gamma_{\gamma W}$. -/
noncomputable def wronskianGW (ψ₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramFGW ψ₁ t * deriv (paramGGW ψ₁) t - deriv (paramFGW ψ₁) t * paramGGW ψ₁ t
theorem wronskianGW_def (ψ₁ : ℝ → ℝ) (t : ℝ) : wronskianGW ψ₁ t =
    paramFGW ψ₁ t * deriv (paramGGW ψ₁) t - deriv (paramFGW ψ₁) t * paramGGW ψ₁ t := by rfl
/-- Exact evaluation $\Omega_1 = -\psi_1'/4$ for $\gamma_{\gamma W}$. -/
theorem wronskianGW_eq {ψ₁ : ℝ → ℝ} {t : ℝ} (hψ₁ : DifferentiableAt ℝ ψ₁ t) :
    wronskianGW ψ₁ t = -deriv ψ₁ t / 4 := by
  rw [wronskianGW_def, wronskian_of_half_deriv (f := paramFGW ψ₁) (g := paramGGW ψ₁)
    (hasDerivAt_half_sinh hψ₁) (hasDerivAt_half_cosh hψ₁), paramFGW_def, paramGGW_def]
  linear_combination -(deriv ψ₁ t / 4) * Real.cosh_sq_sub_sinh_sq (ψ₁ t)

/-- Equation (3.22): transversal vector field $N_{\gamma W}$. -/
noncomputable def transversalNGW (ψ₁ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let c := Real.cosh (ψ₁ t); let s := Real.sinh (ψ₁ t)
  (-1 / ((1 + m ^ 2) * deriv ψ₁ t)) • ![c - m * s, -s - m * c, -c - m * s, s - m * c]
theorem transversalNGW_def (ψ₁ : ℝ → ℝ) (m t : ℝ) : transversalNGW ψ₁ m t =
    let c := Real.cosh (ψ₁ t); let s := Real.sinh (ψ₁ t)
    (-1 / ((1 + m ^ 2) * deriv ψ₁ t)) • ![c - m * s, -s - m * c, -c - m * s, s - m * c] := by rfl
/-- Equation (3.23): transversal vector field $W_{\gamma W}$. -/
noncomputable def transversalWGW (ψ₁ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let c := Real.cosh (ψ₁ t); let s := Real.sinh (ψ₁ t)
  (1 / (1 + m ^ 2)) • ![s - m * c, -c - m * s, -s - m * c, c - m * s]
theorem transversalWGW_def (ψ₁ : ℝ → ℝ) (m t : ℝ) : transversalWGW ψ₁ m t =
    let c := Real.cosh (ψ₁ t); let s := Real.sinh (ψ₁ t)
    (1 / (1 + m ^ 2)) • ![s - m * c, -c - m * s, -s - m * c, c - m * s] := by rfl
/-- Repaired derivative coefficients $(n_1^1, n_2^1, n_3^1, n_4^1)$ of $N_{\gamma W}$. -/
noncomputable def derivCoeffsNGW (ψ₁ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let d2 := deriv (deriv ψ₁) t / (deriv ψ₁ t) ^ 2
  let c := Real.cosh (ψ₁ t); let s := Real.sinh (ψ₁ t)
  ![(-1 / (1 + m ^ 2)) * (-d2 * (c - m * s) + s - m * c),
    (1 / (1 + m ^ 2)) * (-d2 * (s + m * c) + c + m * s),
    (1 / (1 + m ^ 2)) * (-d2 * (c + m * s) + s + m * c),
    (-1 / (1 + m ^ 2)) * (-d2 * (s - m * c) + c - m * s)]
theorem derivCoeffsNGW_def (ψ₁ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNGW ψ₁ m t =
    let d2 := deriv (deriv ψ₁) t / (deriv ψ₁ t) ^ 2
    let c := Real.cosh (ψ₁ t); let s := Real.sinh (ψ₁ t)
    ![(-1 / (1 + m ^ 2)) * (-d2 * (c - m * s) + s - m * c),
      (1 / (1 + m ^ 2)) * (-d2 * (s + m * c) + c + m * s),
      (1 / (1 + m ^ 2)) * (-d2 * (c + m * s) + s + m * c),
      (-1 / (1 + m ^ 2)) * (-d2 * (s - m * c) + c - m * s)] := by rfl
/-- Derivative of $N_{\gamma W}$ equals `derivCoeffsNGW` when $\psi_1'(t) \neq 0$. -/
theorem deriv_transversalNGW {ψ₁ : ℝ → ℝ} {m t : ℝ} (hψ₁ : DifferentiableAt ℝ ψ₁ t)
    (hdψ₁ : DifferentiableAt ℝ (deriv ψ₁) t) (hd0 : deriv ψ₁ t ≠ 0) :
    deriv (transversalNGW ψ₁ m) t = derivCoeffsNGW ψ₁ m t := by
  have dsh := (Real.hasDerivAt_sinh (ψ₁ t)).comp t hψ₁.hasDerivAt
  have dch := (Real.hasDerivAt_cosh (ψ₁ t)).comp t hψ₁.hasDerivAt
  rw [show transversalNGW ψ₁ m = _ from funext (transversalNGW_def ψ₁ m)]
  erw [deriv_inv_quad_vec4 (-1) m t hdψ₁ hd0 (dch.sub (dsh.const_mul m))
    (dsh.neg.sub (dch.const_mul m)) (dch.neg.sub (dsh.const_mul m)) (dsh.sub (dch.const_mul m))]
  ext i; fin_cases i <;> simp only [derivCoeffsNGW_def] <;> dsimp <;> field_simp [hd0] <;> ring
/-- Comparison between `transversalNGW` and `transversalNOfParam`. -/
theorem transversalNGW_eq_neg_transversalNOfParam (ψ₁ : ℝ → ℝ) {m t : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ t) (hd0 : deriv ψ₁ t ≠ 0) :
    transversalNGW ψ₁ m t = -transversalNOfParam (paramFGW ψ₁) (paramGGW ψ₁) m t := by
  rw [transversalNGW_def, transversalN_of_half_param (paramFGW ψ₁) (paramGGW ψ₁)
    (-1 / ((1 + m ^ 2) * deriv ψ₁ t)) (-1) (Real.sinh (ψ₁ t)) (Real.cosh (ψ₁ t))
    (hasDerivAt_half_sinh hψ₁).differentiableAt (hasDerivAt_half_cosh hψ₁).differentiableAt
    (by norm_num) hd0 (by simp only [one_div, neg_div, ← inv_neg]; congr 1; ring)
    (by rw [← wronskianGW_def, wronskianGW_eq hψ₁]; ring)
    (by rw [paramFGW_def]; ring) (by rw [paramGGW_def]; ring)]
/-- Comparison between `transversalWGW` and `transversalWOfParam`. -/
theorem transversalWGW_eq_neg_transversalWOfParam (ψ₁ : ℝ → ℝ) {m t : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ t) (hd0 : deriv ψ₁ t ≠ 0) :
    transversalWGW ψ₁ m t = -transversalWOfParam (paramFGW ψ₁) (paramGGW ψ₁) m t := by
  rw [transversalWGW_def, transversalW_of_half_param (paramFGW ψ₁) (paramGGW ψ₁)
    (1 / (1 + m ^ 2)) (-1) (Real.cosh (ψ₁ t)) (Real.sinh (ψ₁ t))
    (hasDerivAt_half_sinh hψ₁) (hasDerivAt_half_cosh hψ₁) (by norm_num) hd0
    (by simp only [one_div, neg_div, ← inv_neg]; congr 1; ring)
    (by rw [← wronskianGW_def, wronskianGW_eq hψ₁]; ring)
    (by field_simp [hd0]) (by field_simp [hd0])]

/-! ### 2. The $\xi N$-Smarandache Curve (Definition 3, Equations (3.24)–(3.31)) -/

/-- Exact $E_2^4$ quadratic norm of $\gamma_{\xi N}(t)$: equals $\sinh(2\psi_2(t))$. -/
theorem innerE24_smarandacheXiN_self (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheXiN F ψ₂ t) (smarandacheXiN F ψ₂ t) = Real.sinh (2 * ψ₂ t) := by
  rw [smarandacheXiN_eq_frameCombo, innerE24_frameCombo_self, Real.sinh_two_mul]; ring
/-- $\gamma_{\xi N}(t)$ lies on $\mathbb{Q}_2^3$ if and only if $\psi_2(t) = 0$. -/
theorem isNullVec_smarandacheXiN_iff (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    IsNullVec (smarandacheXiN F ψ₂ t) ↔ ψ₂ t = 0 := by
  rw [isNullVec_iff, innerE24_smarandacheXiN_self, Real.sinh_eq_zero]; norm_num
/-- Equation (3.25): derivative of $\gamma_{\xi N}$ in the natural Frenet frame. -/
theorem deriv_smarandacheXiN (F : NaturalFrenetFrame) {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : DifferentiableAt ℝ ψ₂ t) :
    deriv (smarandacheXiN F ψ₂) t =
      F.frameCombo t (F.κ₁ t * Real.sinh (ψ₂ t) + F.κ₂ t * Real.cosh (ψ₂ t))
        (deriv ψ₂ t * Real.cosh (ψ₂ t) + F.h t * Real.sinh (ψ₂ t))
        (deriv ψ₂ t * Real.sinh (ψ₂ t) - F.h t * Real.cosh (ψ₂ t)) (-Real.cosh (ψ₂ t)) := by
  have dsh : HasDerivAt (fun s => Real.sinh (ψ₂ s)) (Real.cosh (ψ₂ t) * deriv ψ₂ t) t :=
    (Real.hasDerivAt_sinh (ψ₂ t)).comp t hψ₂.hasDerivAt
  have dch : HasDerivAt (fun s => Real.cosh (ψ₂ s)) (Real.sinh (ψ₂ t) * deriv ψ₂ t) t :=
    (Real.hasDerivAt_cosh (ψ₂ t)).comp t hψ₂.hasDerivAt
  rw [show smarandacheXiN F ψ₂ = _ from funext (smarandacheXiN_eq_frameCombo F ψ₂),
    F.deriv_frameCombo (differentiableAt_const 0) dsh.differentiableAt
      dch.differentiableAt (differentiableAt_const 0), dsh.deriv, dch.deriv, deriv_const']
  congr 1 <;> ring
/-- Exact $E_2^4$ squared velocity norm $\langle \gamma_{\xi N}', \gamma_{\xi N}' \rangle$. -/
theorem innerE24_deriv_smarandacheXiN_self (F : NaturalFrenetFrame) {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : DifferentiableAt ℝ ψ₂ t) :
    innerE24 (deriv (smarandacheXiN F ψ₂) t) (deriv (smarandacheXiN F ψ₂) t) =
      ((deriv ψ₂ t) ^ 2 - F.h t ^ 2 - F.κ₁ t) * Real.sinh (2 * ψ₂ t) -
        2 * F.κ₂ t * Real.cosh (ψ₂ t) ^ 2 - 2 * deriv ψ₂ t * F.h t := by
  rw [deriv_smarandacheXiN F hψ₂, innerE24_frameCombo_self, Real.sinh_two_mul]
  linear_combination -2 * deriv ψ₂ t * F.h t * Real.cosh_sq_sub_sinh_sq (ψ₂ t)

/-- Equation (3.26): radicand and frame-coordinate speed factor $M_2$ for $\gamma_{\xi N}$. -/
noncomputable def speedRadicandXiN (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(F.κ₁ t) ^ 2 * Real.sinh (ψ₂ t) ^ 2 + (1 - F.κ₂ t ^ 2) * Real.cosh (ψ₂ t) ^ 2 -
    (deriv ψ₂ t) ^ 2 + F.h t ^ 2 -
    Real.sinh (2 * ψ₂ t) * (F.κ₁ t * F.κ₂ t + 2 * deriv ψ₂ t * F.h t)
theorem speedRadicandXiN_def (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    speedRadicandXiN F ψ₂ t =
      -(F.κ₁ t) ^ 2 * Real.sinh (ψ₂ t) ^ 2 + (1 - F.κ₂ t ^ 2) * Real.cosh (ψ₂ t) ^ 2 -
        (deriv ψ₂ t) ^ 2 + F.h t ^ 2 -
        Real.sinh (2 * ψ₂ t) * (F.κ₁ t * F.κ₂ t + 2 * deriv ψ₂ t * F.h t) := by rfl
/-- Frame-coordinate speed factor $M_2$ for $\gamma_{\xi N}$ (Equation (3.26)). -/
noncomputable def speedFactorXiN (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandXiN F ψ₂ t)
theorem speedFactorXiN_def (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    speedFactorXiN F ψ₂ t = Real.sqrt (speedRadicandXiN F ψ₂ t) := by rfl
/-- Algebraic match between `frameCoordNormSq` of the Eq. (3.25) coefficients and $M_2^2$. -/
theorem frameCoordNormSq_XiN_eq (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    frameCoordNormSq (F.κ₁ t * Real.sinh (ψ₂ t) + F.κ₂ t * Real.cosh (ψ₂ t))
        (deriv ψ₂ t * Real.cosh (ψ₂ t) + F.h t * Real.sinh (ψ₂ t))
        (deriv ψ₂ t * Real.sinh (ψ₂ t) - F.h t * Real.cosh (ψ₂ t)) (-Real.cosh (ψ₂ t)) =
      speedRadicandXiN F ψ₂ t := by
  simp only [frameCoordNormSq_apply, speedRadicandXiN_def, Real.sinh_two_mul]
  linear_combination (-(deriv ψ₂ t) ^ 2 + F.h t ^ 2) * Real.cosh_sq_sub_sinh_sq (ψ₂ t)

/-- Unnormalized first-derivative coefficients $(a_1^2, a_2^2, a_3^2, a_4^2)$ in Equation (3.27). -/
noncomputable def rawTangentCoeffsXiN (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
  ![F.κ₁ t * s + F.κ₂ t * c, deriv ψ₂ t * c + F.h t * s, deriv ψ₂ t * s - F.h t * c, -c]
theorem rawTangentCoeffsXiN_def (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    rawTangentCoeffsXiN F ψ₂ t = let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
      ![F.κ₁ t * s + F.κ₂ t * c, deriv ψ₂ t * c + F.h t * s,
        deriv ψ₂ t * s - F.h t * c, -c] := by rfl
/-- Second-derivative frame coefficients $(n_1^2, n_2^2, n_3^2, n_4^2)$ in Equation (3.28). -/
noncomputable def accelCoeffsXiN (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let a := fun s => rawTangentCoeffsXiN F ψ₂ s; let M := speedFactorXiN F ψ₂ t
  let dM := deriv (speedFactorXiN F ψ₂) t; let ch := Real.cosh (ψ₂ t)
  ![-dM / M ^ 3 * a t 0 + (deriv (fun s => a s 0) t + a t 1 * F.κ₁ t + a t 2 * F.κ₂ t) / M ^ 2,
    -dM / M ^ 3 * a t 1 + (a t 0 + deriv (fun s => a s 1) t + F.h t * a t 1 + F.κ₂ t * ch) / M ^ 2,
    -dM / M ^ 3 * a t 2 + (deriv (fun s => a s 2) t - F.h t * a t 2 + F.κ₁ t * ch) / M ^ 2,
    -dM / M ^ 3 * a t 3 - (deriv ψ₂ t * Real.sinh (ψ₂ t) + a t 2) / M ^ 2]
theorem accelCoeffsXiN_def (F : NaturalFrenetFrame) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    accelCoeffsXiN F ψ₂ t = let a := fun s => rawTangentCoeffsXiN F ψ₂ s
      let M := speedFactorXiN F ψ₂ t; let dM := deriv (speedFactorXiN F ψ₂) t
      let ch := Real.cosh (ψ₂ t)
      ![-dM / M ^ 3 * a t 0 + (deriv (fun s => a s 0) t + a t 1 * F.κ₁ t + a t 2 * F.κ₂ t) / M ^ 2,
        -dM / M ^ 3 * a t 1 +
          (a t 0 + deriv (fun s => a s 1) t + F.h t * a t 1 + F.κ₂ t * ch) / M ^ 2,
        -dM / M ^ 3 * a t 2 + (deriv (fun s => a s 2) t - F.h t * a t 2 + F.κ₁ t * ch) / M ^ 2,
        -dM / M ^ 3 * a t 3 - (deriv ψ₂ t * Real.sinh (ψ₂ t) + a t 2) / M ^ 2] := by rfl

/-- Equation (3.28): derivative of $\xi_{\gamma_{\xi N}} = \frac{1}{M_2}\sum a_i^2 E_i$ scaled by
$1/M_2$. -/
theorem deriv_unitTangentXiN (F : NaturalFrenetFrame) {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : DifferentiableAt ℝ ψ₂ t) (hdψ₂ : DifferentiableAt ℝ (deriv ψ₂) t)
    (hh : DifferentiableAt ℝ F.h t) (hk1 : DifferentiableAt ℝ F.κ₁ t)
    (hk2 : DifferentiableAt ℝ F.κ₂ t) (hpos : 0 < speedRadicandXiN F ψ₂ t) :
    (speedFactorXiN F ψ₂ t)⁻¹ •
      deriv (fun s => F.frameCombo s (rawTangentCoeffsXiN F ψ₂ s 0 / speedFactorXiN F ψ₂ s)
        (rawTangentCoeffsXiN F ψ₂ s 1 / speedFactorXiN F ψ₂ s)
        (rawTangentCoeffsXiN F ψ₂ s 2 / speedFactorXiN F ψ₂ s)
        (rawTangentCoeffsXiN F ψ₂ s 3 / speedFactorXiN F ψ₂ s)) t =
      F.frameCombo t (accelCoeffsXiN F ψ₂ t 0) (accelCoeffsXiN F ψ₂ t 1)
        (accelCoeffsXiN F ψ₂ t 2) (accelCoeffsXiN F ψ₂ t 3) := by
  have hsh := Real.differentiable_sinh.differentiableAt.comp t hψ₂
  have hch := Real.differentiable_cosh.differentiableAt.comp t hψ₂
  have hsh2 := Real.differentiable_sinh.differentiableAt.comp t (hψ₂.const_mul 2)
  have hrad : DifferentiableAt ℝ (speedRadicandXiN F ψ₂) t :=
    (((((hk1.pow 2).neg.mul (hsh.pow 2)).add
      (((differentiableAt_const 1).sub (hk2.pow 2)).mul (hch.pow 2))).sub
      (hdψ₂.pow 2)).add (hh.pow 2)).sub
      (hsh2.mul ((hk1.mul hk2).add ((hdψ₂.const_mul 2).mul hh)))
  have hM : DifferentiableAt ℝ (speedFactorXiN F ψ₂) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorXiN F ψ₂ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have ha : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => rawTangentCoeffsXiN F ψ₂ s i) t := fun i => by
    fin_cases i <;> simp only [rawTangentCoeffsXiN_def] <;> dsimp
    · exact (hk1.mul hsh).add (hk2.mul hch)
    · exact (hdψ₂.mul hch).add (hh.mul hsh)
    · exact (hdψ₂.mul hsh).sub (hh.mul hch)
    · exact hch.neg
  have dch : HasDerivAt (fun s => Real.cosh (ψ₂ s)) (Real.sinh (ψ₂ t) * deriv ψ₂ t) t :=
    (Real.hasDerivAt_cosh (ψ₂ t)).comp t hψ₂.hasDerivAt
  have hd3 : deriv (fun s => rawTangentCoeffsXiN F ψ₂ s 3) t =
      -(Real.sinh (ψ₂ t) * deriv ψ₂ t) := by
    simpa [rawTangentCoeffsXiN_def] using dch.neg.deriv
  simp_rw [frameCombo_div_eq_inv_smul]
  rw [deriv_normalized_frameCombo F hM hM0 (ha 0) (ha 1) (ha 2) (ha 3), hd3, smul_frameCombo,
    smul_frameCombo]
  refine frameCombo_congr ?_ ?_ ?_ ?_ <;>
    simp only [accelCoeffsXiN_def, rawTangentCoeffsXiN_def] <;> dsimp <;> field_simp [hM0] <;> ring
/-- Cone coordinate parameter $f = \frac{1}{2}\cosh\psi_2$ for $\gamma_{\xi N}$. -/
noncomputable def paramFXiN (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ := Real.cosh (ψ₂ t) / 2
theorem paramFXiN_def (ψ₂ : ℝ → ℝ) (t : ℝ) : paramFXiN ψ₂ t = Real.cosh (ψ₂ t) / 2 := by rfl
/-- Cone coordinate parameter $g = \frac{1}{2}\sinh\psi_2$ for $\gamma_{\xi N}$. -/
noncomputable def paramGXiN (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ := Real.sinh (ψ₂ t) / 2
theorem paramGXiN_def (ψ₂ : ℝ → ℝ) (t : ℝ) : paramGXiN ψ₂ t = Real.sinh (ψ₂ t) / 2 := by rfl
/-- Wronskian $\Omega_2 = f g' - f' g$ for $\gamma_{\xi N}$ (Equation (3.29)). -/
noncomputable def wronskianXiN (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramFXiN ψ₂ t * deriv (paramGXiN ψ₂) t - deriv (paramFXiN ψ₂) t * paramGXiN ψ₂ t
theorem wronskianXiN_def (ψ₂ : ℝ → ℝ) (t : ℝ) : wronskianXiN ψ₂ t =
    paramFXiN ψ₂ t * deriv (paramGXiN ψ₂) t - deriv (paramFXiN ψ₂) t * paramGXiN ψ₂ t := by rfl
/-- Equation (3.29): $\Omega_2 = \psi_2'/4$ for $\gamma_{\xi N}$. -/
theorem wronskianXiN_eq {ψ₂ : ℝ → ℝ} {t : ℝ} (hψ₂ : DifferentiableAt ℝ ψ₂ t) :
    wronskianXiN ψ₂ t = deriv ψ₂ t / 4 := by
  rw [wronskianXiN_def, wronskian_of_half_deriv (f := paramFXiN ψ₂) (g := paramGXiN ψ₂)
    (hasDerivAt_half_cosh hψ₂) (hasDerivAt_half_sinh hψ₂), paramFXiN_def, paramGXiN_def]
  linear_combination (deriv ψ₂ t / 4) * Real.cosh_sq_sub_sinh_sq (ψ₂ t)
/-- Equation (3.30): transversal vector field $N_{\xi N}$ (repaired $\psi_2'$ denominator). -/
noncomputable def transversalNXiN (ψ₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
  (1 / ((1 + m ^ 2) * deriv ψ₂ t)) • ![s - m * c, -c - m * s, -s - m * c, c - m * s]
theorem transversalNXiN_def (ψ₂ : ℝ → ℝ) (m t : ℝ) : transversalNXiN ψ₂ m t =
    let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
    (1 / ((1 + m ^ 2) * deriv ψ₂ t)) • ![s - m * c, -c - m * s, -s - m * c, c - m * s] := by rfl
/-- Equation (3.31): transversal vector field $W_{\xi N}$. -/
noncomputable def transversalWXiN (ψ₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
  (-1 / (1 + m ^ 2)) • ![c - m * s, -s - m * c, -c - m * s, s - m * c]
theorem transversalWXiN_def (ψ₂ : ℝ → ℝ) (m t : ℝ) : transversalWXiN ψ₂ m t =
    let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
    (-1 / (1 + m ^ 2)) • ![c - m * s, -s - m * c, -c - m * s, s - m * c] := by rfl
/-- Derivative coefficients $(\Upsilon_1^2, \Upsilon_2^2, \Upsilon_3^2, \Upsilon_4^2)$ of
$N_{\xi N}$. -/
noncomputable def derivCoeffsNXiN (ψ₂ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let d2 := deriv (deriv ψ₂) t / (deriv ψ₂ t) ^ 2
  let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
  ![(1 / (1 + m ^ 2)) * (-d2 * (s - m * c) + c - m * s),
    (1 / (1 + m ^ 2)) * (d2 * (c + m * s) - s - m * c),
    (1 / (1 + m ^ 2)) * (d2 * (s + m * c) - c - m * s),
    (1 / (1 + m ^ 2)) * (-d2 * (c - m * s) + s - m * c)]
theorem derivCoeffsNXiN_def (ψ₂ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNXiN ψ₂ m t =
    let d2 := deriv (deriv ψ₂) t / (deriv ψ₂ t) ^ 2
    let s := Real.sinh (ψ₂ t); let c := Real.cosh (ψ₂ t)
    ![(1 / (1 + m ^ 2)) * (-d2 * (s - m * c) + c - m * s),
      (1 / (1 + m ^ 2)) * (d2 * (c + m * s) - s - m * c),
      (1 / (1 + m ^ 2)) * (d2 * (s + m * c) - c - m * s),
      (1 / (1 + m ^ 2)) * (-d2 * (c - m * s) + s - m * c)] := by rfl
/-- Derivative of $N_{\xi N}$ equals `derivCoeffsNXiN` when $\psi_2'(t) \neq 0$. -/
theorem deriv_transversalNXiN {ψ₂ : ℝ → ℝ} {m t : ℝ} (hψ₂ : DifferentiableAt ℝ ψ₂ t)
    (hdψ₂ : DifferentiableAt ℝ (deriv ψ₂) t) (hd0 : deriv ψ₂ t ≠ 0) :
    deriv (transversalNXiN ψ₂ m) t = derivCoeffsNXiN ψ₂ m t := by
  have dsh := (Real.hasDerivAt_sinh (ψ₂ t)).comp t hψ₂.hasDerivAt
  have dch := (Real.hasDerivAt_cosh (ψ₂ t)).comp t hψ₂.hasDerivAt
  rw [show transversalNXiN ψ₂ m = _ from funext (transversalNXiN_def ψ₂ m)]
  erw [deriv_inv_quad_vec4 1 m t hdψ₂ hd0 (dsh.sub (dch.const_mul m))
    (dch.neg.sub (dsh.const_mul m)) (dsh.neg.sub (dch.const_mul m)) (dch.sub (dsh.const_mul m))]
  ext i; fin_cases i <;> simp only [derivCoeffsNXiN_def] <;> dsimp <;> field_simp [hd0] <;> ring
/-- Comparison between `transversalNXiN` and `transversalNOfParam`. -/
theorem transversalNXiN_eq_neg_transversalNOfParam (ψ₂ : ℝ → ℝ) {m t : ℝ}
    (hψ₂ : DifferentiableAt ℝ ψ₂ t) (hd0 : deriv ψ₂ t ≠ 0) :
    transversalNXiN ψ₂ m t = -transversalNOfParam (paramFXiN ψ₂) (paramGXiN ψ₂) m t := by
  rw [transversalNXiN_def, transversalN_of_half_param (paramFXiN ψ₂) (paramGXiN ψ₂)
    (1 / ((1 + m ^ 2) * deriv ψ₂ t)) 1 (Real.cosh (ψ₂ t)) (Real.sinh (ψ₂ t))
    (hasDerivAt_half_cosh hψ₂).differentiableAt (hasDerivAt_half_sinh hψ₂).differentiableAt
    one_ne_zero hd0 (by ring) (by rw [← wronskianXiN_def, wronskianXiN_eq hψ₂]; ring)
    (by rw [paramFXiN_def]; ring) (by rw [paramGXiN_def]; ring)]
/-- Comparison between `transversalWXiN` and `transversalWOfParam`. -/
theorem transversalWXiN_eq_neg_transversalWOfParam (ψ₂ : ℝ → ℝ) {m t : ℝ}
    (hψ₂ : DifferentiableAt ℝ ψ₂ t) (hd0 : deriv ψ₂ t ≠ 0) :
    transversalWXiN ψ₂ m t = -transversalWOfParam (paramFXiN ψ₂) (paramGXiN ψ₂) m t := by
  rw [transversalWXiN_def, transversalW_of_half_param (paramFXiN ψ₂) (paramGXiN ψ₂)
    (-1 / (1 + m ^ 2)) 1 (Real.sinh (ψ₂ t)) (Real.cosh (ψ₂ t))
    (hasDerivAt_half_cosh hψ₂) (hasDerivAt_half_sinh hψ₂) one_ne_zero hd0 (by ring)
    (by rw [← wronskianXiN_def, wronskianXiN_eq hψ₂]; ring)
    (by field_simp [hd0]) (by field_simp [hd0])]

/-! ### 3. The $WN$-Smarandache Curve (Definition 4, Equations (3.32)–(3.39)) -/

/-- Exact $E_2^4$ quadratic norm of $\gamma_{WN}(t)$: vanishes identically. -/
theorem innerE24_smarandacheWN_self (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    innerE24 (smarandacheWN F ψ₃ t) (smarandacheWN F ψ₃ t) = 0 := by
  rw [smarandacheWN_eq_frameCombo, innerE24_frameCombo_self]; ring
/-- The $WN$-Smarandache curve $\gamma_{WN}(t)$ lies identically on the lightlike cone
$\mathbb{Q}_2^3$ for every function $\psi_3$ and every $t \in \mathbb{R}$. -/
theorem isNullVec_smarandacheWN (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    IsNullVec (smarandacheWN F ψ₃ t) := by
  rw [isNullVec_iff, innerE24_smarandacheWN_self]
/-- Equation (3.33): derivative of $\gamma_{WN}$ in the natural Frenet frame. -/
theorem deriv_smarandacheWN (F : NaturalFrenetFrame) {ψ₃ : ℝ → ℝ} {t : ℝ}
    (hψ₃ : DifferentiableAt ℝ ψ₃ t) :
    deriv (smarandacheWN F ψ₃) t =
      F.frameCombo t (F.κ₂ t * Real.sin (ψ₃ t)) (-F.κ₂ t * Real.cos (ψ₃ t))
        ((deriv ψ₃ t - F.κ₁ t) * Real.cos (ψ₃ t) - F.h t * Real.sin (ψ₃ t))
        (-(1 + deriv ψ₃ t) * Real.sin (ψ₃ t)) := by
  have hsin : HasDerivAt (fun s => Real.sin (ψ₃ s)) (Real.cos (ψ₃ t) * deriv ψ₃ t) t :=
    (Real.hasDerivAt_sin (ψ₃ t)).comp t hψ₃.hasDerivAt
  have hcos : HasDerivAt (fun s => Real.cos (ψ₃ s)) (-Real.sin (ψ₃ t) * deriv ψ₃ t) t :=
    (Real.hasDerivAt_cos (ψ₃ t)).comp t hψ₃.hasDerivAt
  rw [show smarandacheWN F ψ₃ = _ from funext (smarandacheWN_eq_frameCombo F ψ₃),
    F.deriv_frameCombo (differentiableAt_const 0) (differentiableAt_const 0)
      hsin.differentiableAt hcos.differentiableAt, hsin.deriv, hcos.deriv, deriv_const']
  congr 1 <;> ring
/-- Exact $E_2^4$ squared velocity norm $\langle \gamma_{WN}', \gamma_{WN}' \rangle$. -/
theorem innerE24_deriv_smarandacheWN_self (F : NaturalFrenetFrame) {ψ₃ : ℝ → ℝ} {t : ℝ}
    (hψ₃ : DifferentiableAt ℝ ψ₃ t) :
    innerE24 (deriv (smarandacheWN F ψ₃) t) (deriv (smarandacheWN F ψ₃) t) =
      -2 * F.κ₂ t * (deriv ψ₃ t + Real.sin (ψ₃ t) ^ 2 - F.κ₁ t * Real.cos (ψ₃ t) ^ 2) +
        F.κ₂ t * F.h t * Real.sin (2 * ψ₃ t) := by
  rw [deriv_smarandacheWN F hψ₃, innerE24_frameCombo_self, Real.sin_two_mul]
  linear_combination -2 * F.κ₂ t * deriv ψ₃ t * Real.sin_sq_add_cos_sq (ψ₃ t)
/-- Equation (3.34): radicand and frame-coordinate speed factor $M_3$ for $\gamma_{WN}$. -/
noncomputable def speedRadicandWN (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(F.κ₂ t) ^ 2 + Real.sin (ψ₃ t) ^ 2 * (F.h t ^ 2 + (1 + deriv ψ₃ t) ^ 2) +
    Real.cos (ψ₃ t) ^ 2 * (deriv ψ₃ t - F.κ₁ t) ^ 2 -
    F.h t * (deriv ψ₃ t - F.κ₁ t) * Real.sin (2 * ψ₃ t)
theorem speedRadicandWN_def (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    speedRadicandWN F ψ₃ t =
      -(F.κ₂ t) ^ 2 + Real.sin (ψ₃ t) ^ 2 * (F.h t ^ 2 + (1 + deriv ψ₃ t) ^ 2) +
        Real.cos (ψ₃ t) ^ 2 * (deriv ψ₃ t - F.κ₁ t) ^ 2 -
        F.h t * (deriv ψ₃ t - F.κ₁ t) * Real.sin (2 * ψ₃ t) := by rfl
/-- Frame-coordinate speed factor $M_3$ for $\gamma_{WN}$ (Equation (3.34)). -/
noncomputable def speedFactorWN (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (speedRadicandWN F ψ₃ t)
theorem speedFactorWN_def (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    speedFactorWN F ψ₃ t = Real.sqrt (speedRadicandWN F ψ₃ t) := by rfl
/-- Algebraic match between `frameCoordNormSq` of the Eq. (3.33) coefficients and $M_3^2$. -/
theorem frameCoordNormSq_WN_eq (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    frameCoordNormSq (F.κ₂ t * Real.sin (ψ₃ t)) (-F.κ₂ t * Real.cos (ψ₃ t))
        ((deriv ψ₃ t - F.κ₁ t) * Real.cos (ψ₃ t) - F.h t * Real.sin (ψ₃ t))
        (-(1 + deriv ψ₃ t) * Real.sin (ψ₃ t)) = speedRadicandWN F ψ₃ t := by
  simp only [frameCoordNormSq_apply, speedRadicandWN_def, Real.sin_two_mul]
  linear_combination -(F.κ₂ t) ^ 2 * Real.sin_sq_add_cos_sq (ψ₃ t)
/-- Unnormalized first-derivative coefficients $(b_1^3, b_2^3, b_3^3, b_4^3)$ in Equation (3.33). -/
noncomputable def rawTangentCoeffsWN (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let s := Real.sin (ψ₃ t); let c := Real.cos (ψ₃ t)
  ![F.κ₂ t * s, -F.κ₂ t * c, (deriv ψ₃ t - F.κ₁ t) * c - F.h t * s, -(1 + deriv ψ₃ t) * s]
theorem rawTangentCoeffsWN_def (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    rawTangentCoeffsWN F ψ₃ t = let s := Real.sin (ψ₃ t); let c := Real.cos (ψ₃ t)
      ![F.κ₂ t * s, -F.κ₂ t * c, (deriv ψ₃ t - F.κ₁ t) * c - F.h t * s,
        -(1 + deriv ψ₃ t) * s] := by rfl
/-- Second-derivative frame coefficients $(a_1^3, a_2^3, a_3^3, a_4^3)$ in Equation (3.36). -/
noncomputable def accelCoeffsWN (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let b := fun s => rawTangentCoeffsWN F ψ₃ s; let M := speedFactorWN F ψ₃ t
  let dM := deriv (speedFactorWN F ψ₃) t
  ![-dM / M ^ 3 * b t 0 + (deriv (fun s => b s 0) t + b t 1 * F.κ₁ t + b t 2 * F.κ₂ t) / M ^ 2,
    -dM / M ^ 3 * b t 1 +
      (b t 0 + deriv (fun s => b s 1) t + b t 1 * F.h t - b t 3 * F.κ₂ t) / M ^ 2,
    -dM / M ^ 3 * b t 2 + (deriv (fun s => b s 2) t - b t 2 * F.h t - b t 3 * F.κ₁ t) / M ^ 2,
    -dM / M ^ 3 * b t 3 + (deriv (fun s => b s 3) t - b t 2) / M ^ 2]
theorem accelCoeffsWN_def (F : NaturalFrenetFrame) (ψ₃ : ℝ → ℝ) (t : ℝ) :
    accelCoeffsWN F ψ₃ t = let b := fun s => rawTangentCoeffsWN F ψ₃ s
      let M := speedFactorWN F ψ₃ t; let dM := deriv (speedFactorWN F ψ₃) t
      ![-dM / M ^ 3 * b t 0 + (deriv (fun s => b s 0) t + b t 1 * F.κ₁ t + b t 2 * F.κ₂ t) / M ^ 2,
        -dM / M ^ 3 * b t 1 +
          (b t 0 + deriv (fun s => b s 1) t + b t 1 * F.h t - b t 3 * F.κ₂ t) / M ^ 2,
        -dM / M ^ 3 * b t 2 + (deriv (fun s => b s 2) t - b t 2 * F.h t - b t 3 * F.κ₁ t) / M ^ 2,
        -dM / M ^ 3 * b t 3 + (deriv (fun s => b s 3) t - b t 2) / M ^ 2] := by rfl
/-- Equation (3.36): derivative of $\xi_{\gamma_{WN}} = \frac{1}{M_3}\sum b_i^3 E_i$ scaled by
$1/M_3$. -/
theorem deriv_unitTangentWN (F : NaturalFrenetFrame) {ψ₃ : ℝ → ℝ} {t : ℝ}
    (hψ₃ : DifferentiableAt ℝ ψ₃ t) (hdψ₃ : DifferentiableAt ℝ (deriv ψ₃) t)
    (hh : DifferentiableAt ℝ F.h t) (hk1 : DifferentiableAt ℝ F.κ₁ t)
    (hk2 : DifferentiableAt ℝ F.κ₂ t) (hpos : 0 < speedRadicandWN F ψ₃ t) :
    (speedFactorWN F ψ₃ t)⁻¹ •
      deriv (fun s => F.frameCombo s (rawTangentCoeffsWN F ψ₃ s 0 / speedFactorWN F ψ₃ s)
        (rawTangentCoeffsWN F ψ₃ s 1 / speedFactorWN F ψ₃ s)
        (rawTangentCoeffsWN F ψ₃ s 2 / speedFactorWN F ψ₃ s)
        (rawTangentCoeffsWN F ψ₃ s 3 / speedFactorWN F ψ₃ s)) t =
      F.frameCombo t (accelCoeffsWN F ψ₃ t 0) (accelCoeffsWN F ψ₃ t 1)
        (accelCoeffsWN F ψ₃ t 2) (accelCoeffsWN F ψ₃ t 3) := by
  have hsin := Real.differentiable_sin.differentiableAt.comp t hψ₃
  have hcos := Real.differentiable_cos.differentiableAt.comp t hψ₃
  have hsin2 := Real.differentiable_sin.differentiableAt.comp t (hψ₃.const_mul 2)
  have hrad : DifferentiableAt ℝ (speedRadicandWN F ψ₃) t :=
    (((hk2.pow 2).neg.add ((hsin.pow 2).mul ((hh.pow 2).add
      (((differentiableAt_const 1).add hdψ₃).pow 2)))).add
      ((hcos.pow 2).mul ((hdψ₃.sub hk1).pow 2))).sub ((hh.mul (hdψ₃.sub hk1)).mul hsin2)
  have hM : DifferentiableAt ℝ (speedFactorWN F ψ₃) t := hrad.sqrt hpos.ne'
  have hM0 : speedFactorWN F ψ₃ t ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hb : ∀ i : Fin 4, DifferentiableAt ℝ (fun s => rawTangentCoeffsWN F ψ₃ s i) t := fun i => by
    fin_cases i <;> simp only [rawTangentCoeffsWN_def] <;> dsimp
    · exact hk2.mul hsin
    · exact hk2.neg.mul hcos
    · exact ((hdψ₃.sub hk1).mul hcos).sub (hh.mul hsin)
    · exact ((differentiableAt_const 1).add hdψ₃).neg.mul hsin
  simp_rw [frameCombo_div_eq_inv_smul]
  rw [deriv_normalized_frameCombo F hM hM0 (hb 0) (hb 1) (hb 2) (hb 3), smul_frameCombo,
    smul_frameCombo]
  refine frameCombo_congr ?_ ?_ ?_ ?_ <;>
    simp only [accelCoeffsWN_def, rawTangentCoeffsWN_def] <;> dsimp <;> field_simp [hM0] <;> ring
/-- Cone coordinate parameter $f = \frac{1}{2}\sin\psi_3$ for $\gamma_{WN}$. -/
noncomputable def paramFWN (ψ₃ : ℝ → ℝ) (t : ℝ) : ℝ := Real.sin (ψ₃ t) / 2
theorem paramFWN_def (ψ₃ : ℝ → ℝ) (t : ℝ) : paramFWN ψ₃ t = Real.sin (ψ₃ t) / 2 := by rfl
/-- Cone coordinate parameter $g = \frac{1}{2}\cos\psi_3$ for $\gamma_{WN}$. -/
noncomputable def paramGWN (ψ₃ : ℝ → ℝ) (t : ℝ) : ℝ := Real.cos (ψ₃ t) / 2
theorem paramGWN_def (ψ₃ : ℝ → ℝ) (t : ℝ) : paramGWN ψ₃ t = Real.cos (ψ₃ t) / 2 := by rfl
/-- Wronskian $\Omega_3 = f g' - f' g$ for $\gamma_{WN}$ (Equation (3.37)). -/
noncomputable def wronskianWN (ψ₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramFWN ψ₃ t * deriv (paramGWN ψ₃) t - deriv (paramFWN ψ₃) t * paramGWN ψ₃ t
theorem wronskianWN_def (ψ₃ : ℝ → ℝ) (t : ℝ) : wronskianWN ψ₃ t =
    paramFWN ψ₃ t * deriv (paramGWN ψ₃) t - deriv (paramFWN ψ₃) t * paramGWN ψ₃ t := by rfl
/-- Equation (3.37): $\Omega_3 = -\psi_3'/4$ for $\gamma_{WN}$. -/
theorem wronskianWN_eq {ψ₃ : ℝ → ℝ} {t : ℝ} (hψ₃ : DifferentiableAt ℝ ψ₃ t) :
    wronskianWN ψ₃ t = -deriv ψ₃ t / 4 := by
  rw [wronskianWN_def, wronskian_of_half_deriv (f := paramFWN ψ₃) (g := paramGWN ψ₃)
    (hasDerivAt_half_sin hψ₃) (hasDerivAt_half_cos hψ₃), paramFWN_def, paramGWN_def]
  linear_combination -(deriv ψ₃ t / 4) * Real.sin_sq_add_cos_sq (ψ₃ t)
/-- Equation (3.38): transversal vector field $N_{WN}$. -/
noncomputable def transversalNWN (ψ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let c := Real.cos (ψ₃ t); let s := Real.sin (ψ₃ t)
  (-1 / ((1 + m ^ 2) * deriv ψ₃ t)) • ![c - m * s, -s - m * c, -c - m * s, s - m * c]
theorem transversalNWN_def (ψ₃ : ℝ → ℝ) (m t : ℝ) : transversalNWN ψ₃ m t =
    let c := Real.cos (ψ₃ t); let s := Real.sin (ψ₃ t)
    (-1 / ((1 + m ^ 2) * deriv ψ₃ t)) • ![c - m * s, -s - m * c, -c - m * s, s - m * c] := by rfl
/-- Equation (3.39): transversal vector field $W_{WN}$. -/
noncomputable def transversalWWN (ψ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let c := Real.cos (ψ₃ t); let s := Real.sin (ψ₃ t)
  (1 / (1 + m ^ 2)) • ![-s - m * c, -c + m * s, s - m * c, c + m * s]
theorem transversalWWN_def (ψ₃ : ℝ → ℝ) (m t : ℝ) : transversalWWN ψ₃ m t =
    let c := Real.cos (ψ₃ t); let s := Real.sin (ψ₃ t)
    (1 / (1 + m ^ 2)) • ![-s - m * c, -c + m * s, s - m * c, c + m * s] := by rfl
/-- Repaired derivative coefficients $(n_1^3, n_2^3, n_3^3, n_4^3)$ of $N_{WN}$. -/
noncomputable def derivCoeffsNWN (ψ₃ : ℝ → ℝ) (m t : ℝ) : Fin 4 → ℝ :=
  let d2 := deriv (deriv ψ₃) t / (deriv ψ₃ t) ^ 2
  let c := Real.cos (ψ₃ t); let s := Real.sin (ψ₃ t)
  ![(1 / (1 + m ^ 2)) * (d2 * (c - m * s) + s + m * c),
    (1 / (1 + m ^ 2)) * (-d2 * (s + m * c) + c - m * s),
    (1 / (1 + m ^ 2)) * (-d2 * (c + m * s) - s + m * c),
    (1 / (1 + m ^ 2)) * (d2 * (s - m * c) - c - m * s)]
theorem derivCoeffsNWN_def (ψ₃ : ℝ → ℝ) (m t : ℝ) : derivCoeffsNWN ψ₃ m t =
    let d2 := deriv (deriv ψ₃) t / (deriv ψ₃ t) ^ 2
    let c := Real.cos (ψ₃ t); let s := Real.sin (ψ₃ t)
    ![(1 / (1 + m ^ 2)) * (d2 * (c - m * s) + s + m * c),
      (1 / (1 + m ^ 2)) * (-d2 * (s + m * c) + c - m * s),
      (1 / (1 + m ^ 2)) * (-d2 * (c + m * s) - s + m * c),
      (1 / (1 + m ^ 2)) * (d2 * (s - m * c) - c - m * s)] := by rfl
/-- Derivative of $N_{WN}$ equals `derivCoeffsNWN` when $\psi_3'(t) \neq 0$. -/
theorem deriv_transversalNWN {ψ₃ : ℝ → ℝ} {m t : ℝ} (hψ₃ : DifferentiableAt ℝ ψ₃ t)
    (hdψ₃ : DifferentiableAt ℝ (deriv ψ₃) t) (hd0 : deriv ψ₃ t ≠ 0) :
    deriv (transversalNWN ψ₃ m) t = derivCoeffsNWN ψ₃ m t := by
  have dsin := (Real.hasDerivAt_sin (ψ₃ t)).comp t hψ₃.hasDerivAt
  have dcos := (Real.hasDerivAt_cos (ψ₃ t)).comp t hψ₃.hasDerivAt
  rw [show transversalNWN ψ₃ m = _ from funext (transversalNWN_def ψ₃ m)]
  erw [deriv_inv_quad_vec4 (-1) m t hdψ₃ hd0 (dcos.sub (dsin.const_mul m))
    (dsin.neg.sub (dcos.const_mul m)) (dcos.neg.sub (dsin.const_mul m))
    (dsin.sub (dcos.const_mul m))]
  ext i; fin_cases i <;> simp only [derivCoeffsNWN_def] <;> dsimp <;> field_simp [hd0] <;> ring
/-- Comparison between `transversalNWN` and `transversalNOfParam`. -/
theorem transversalNWN_eq_neg_transversalNOfParam (ψ₃ : ℝ → ℝ) {m t : ℝ}
    (hψ₃ : DifferentiableAt ℝ ψ₃ t) (hd0 : deriv ψ₃ t ≠ 0) :
    transversalNWN ψ₃ m t = -transversalNOfParam (paramFWN ψ₃) (paramGWN ψ₃) m t := by
  rw [transversalNWN_def, transversalN_of_half_param (paramFWN ψ₃) (paramGWN ψ₃)
    (-1 / ((1 + m ^ 2) * deriv ψ₃ t)) (-1) (Real.sin (ψ₃ t)) (Real.cos (ψ₃ t))
    (hasDerivAt_half_sin hψ₃).differentiableAt (hasDerivAt_half_cos hψ₃).differentiableAt
    (by norm_num) hd0 (by simp only [one_div, neg_div, ← inv_neg]; congr 1; ring)
    (by rw [← wronskianWN_def, wronskianWN_eq hψ₃]; ring)
    (by rw [paramFWN_def]; ring) (by rw [paramGWN_def]; ring)]
/-- Comparison between `transversalWWN` and `transversalWOfParam`. -/
theorem transversalWWN_eq_neg_transversalWOfParam (ψ₃ : ℝ → ℝ) {m t : ℝ}
    (hψ₃ : DifferentiableAt ℝ ψ₃ t) (hd0 : deriv ψ₃ t ≠ 0) :
    transversalWWN ψ₃ m t = -transversalWOfParam (paramFWN ψ₃) (paramGWN ψ₃) m t := by
  rw [transversalWWN_def]
  convert transversalW_of_half_param (paramFWN ψ₃) (paramGWN ψ₃) (m := m)
    (1 / (1 + m ^ 2)) (-1) (Real.cos (ψ₃ t)) (-Real.sin (ψ₃ t))
    (hasDerivAt_half_sin hψ₃) (hasDerivAt_half_cos hψ₃) (by norm_num) hd0
    (by simp only [one_div, neg_div, ← inv_neg]; congr 1; ring)
    (by rw [← wronskianWN_def, wronskianWN_eq hψ₃]; ring)
    (by field_simp [hd0]) (by field_simp [hd0]) using 2
  ext i; fin_cases i <;> simp

end Papers.arxiv_2512_22204

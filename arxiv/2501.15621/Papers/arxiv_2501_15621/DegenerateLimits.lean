module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_15621.PeriodicWaveforms
public import Papers.arxiv_2501_15621.TravelingWaves

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Degenerate Limits and Two-Parameter Instability-Cascade Family

This file formalizes two explicit waveform reductions for the focusing modified Korteweg-de Vries
(mKdV) equation:

1. **Degenerate phase-plane limits ($d = d_1, d_2, d_3$)**:
   - At $d = d_1$ ($u_1 = u_2$), `periodicWaveform2` reduces to the constant solution $u_1$.
   - At $d = d_2$ ($u_3 = u_4$), `realRootModulus` vanishes, `periodicWaveform1` reduces to the
     trigonometric periodic solution, and `periodicWaveform3` reduces to the constant $u_3$.
   - At $d = d_3$ ($u_3 \to u_2^-$ or $\eta \to 0^+$ with $u_4 < u_2 < u_1$), `realRootModulus`
     and `complexRootModulus` both tend to $1^-$ (with boundary value $1$); `periodicWaveform1`
     converges pointwise to the first hyperbolic solitary wave `solitaryWaveform1`,
     `periodicWaveform2` converges pointwise to the second hyperbolic solitary wave
     `solitaryWaveformCosh` (proved identically equal to `solitaryWaveformTanh`), and
     `periodicWaveform3` reduces to the constant $u_2$ at $u_2 = u_3$. Both solitary waves are
     verified to solve the first-, second-, and third-order traveling-wave ODEs and the full
     focusing mKdV PDE.
2. **Two-parameter instability-cascade family**:
   Parameterizing the complex-conjugate root family by $u_1' = -\kappa + \epsilon$, $u_2' = \kappa$,
   $\gamma = -\epsilon / 2$, $\eta = \sqrt{1 - \kappa^2}$ produces `cascadeWaveform`, which
   satisfies the complex Vieta relations and the focusing mKdV PDE for $\kappa^2 < 1$ and reduces
   at $\epsilon = 0$ to the cnoidal wave `cnoidalWave`.

All results are proved under standard Lean axioms.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - Section 2 degenerate limits ($d = d_1, d_2, d_3$, L330–350):
    `periodicWaveform2_self`, `realRootModulus_eq_zero_of_eq_right`,
    `periodicWaveform1_eq_trig_of_eq_right`, `periodicWaveform3_eq_const_of_eq_right`,
    `realRootModulus_eq_one_of_eq_mid`, `periodicWaveform3_eq_const_of_eq_mid`,
    `solitaryWaveform1`, `solitaryWaveform1_neg`, `solitaryWaveform1_zero`,
    `contDiff_solitaryWaveform1`, `hasDerivAt_solitaryWaveform1`,
    `isFirstOrderInvariant_solitaryWaveform1`, `isTravelingProfile2_solitaryWaveform1`,
    `isTravelingProfile3_solitaryWaveform1`, `isMKdVSolution_solitaryWaveform1`,
    `tendsto_periodicWaveform1_solitaryWaveform1`, `solitaryWaveformCosh`,
    `solitaryWaveformTanh`, `solitaryWaveformCosh_eq_solitaryWaveformTanh`,
    `complexRootDelta_eta_zero`, `complexRootMu_eta_zero`, `complexRootModulus_eta_zero`,
    `tendsto_periodicWaveform2_solitaryWaveformCosh`, `solitaryWaveformCosh_neg`,
    `solitaryWaveformCosh_zero`, `solitaryWaveformCosh_mem_Ico`, `solitaryWaveformCosh_mem_Icc`,
    `contDiff_solitaryWaveformCosh`, `hasDerivAt_solitaryWaveformCosh`,
    `isFirstOrderInvariant_solitaryWaveformCosh`, `isTravelingProfile2_solitaryWaveformCosh`,
    `isTravelingProfile3_solitaryWaveformCosh`, `isMKdVSolution_solitaryWaveformCosh`.
  - Section 5.2 instability-cascade unfolding (`\label{solution_2_1}`, L719–737):
    `cascadeDelta`, `cascadeMu`, `cascadeModulus`, `cascadeWaveform`, `cascadeDelta_eq`,
    `cascadeMu_eq`, `two_mul_cascadeModulus_sq`, `cascadeWaveform_eq_jacobiCn`,
    `cascadeDelta_zero_right`, `cascadeMu_zero_right`, `cascadeModulus_zero_right`,
    `cascadeWaveform_zero_right`, `satisfiesComplexVietaRelations_cascade`,
    `isFirstOrderInvariant_cascadeWaveform`, `isTravelingProfile2_cascadeWaveform`,
    `isTravelingProfile3_cascadeWaveform`, `isMKdVSolution_cascadeWaveform`,
    `cascadeModulus_tex734_counterexample`.

## Formalization Notes

* `MKDVstabilityPerWave.tex:734` (`arXiv:2501.15621v1`):
  The printed formula for $2 k^2$ in the two-parameter cascade family writes
  $(\kappa - \frac{\epsilon}{2})(-\kappa + \frac{3}{2}\epsilon)$ in the numerator, whereas
  substituting $u_1' = -\kappa + \epsilon$, $u_2' = \kappa$, $\gamma = -\epsilon / 2$,
  $\eta = \sqrt{1 - \kappa^2}$ into Proposition 1 yields
  $(u_2' - \gamma)(u_1' - \gamma) = (\kappa + \frac{\epsilon}{2})(-\kappa + \frac{3}{2}\epsilon)$.
  The corrected identity is proved in `two_mul_cascadeModulus_sq` and the discrepancy at
  $\kappa = \frac{1}{2}$, $\epsilon = \frac{1}{2}$ is established in
  `cascadeModulus_tex734_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open TauCeti.Real
open scoped Topology

/-! ### Degenerate limits ($d = d_1, d_2, d_3$) -/

/-- At $d = d_1$ ($u_1 = u_2$), `periodicWaveform2` degenerates to the constant profile $u_1$. -/
theorem periodicWaveform2_self (u₁ γ η x : ℝ) :
    periodicWaveform2 u₁ u₁ γ η x = u₁ := by
  simp [periodicWaveform2_apply]

/-- At $d = d_2$ ($u_3 = u_4$), the four-real-root elliptic modulus vanishes. -/
theorem realRootModulus_eq_zero_of_eq_right (u₁ u₂ u₃ : ℝ) :
    realRootModulus u₁ u₂ u₃ u₃ = 0 := by
  simp [realRootModulus_apply]

/-- At $d = d_2$ ($u_3 = u_4$), `periodicWaveform1` reduces to the trigonometric periodic
waveform with $\mathrm{sn}(\nu x, 0) = \sin(\nu x)$. -/
theorem periodicWaveform1_eq_trig_of_eq_right (u₁ u₂ u₃ x : ℝ) :
    periodicWaveform1 u₁ u₂ u₃ u₃ x =
      u₃ + (u₁ - u₃) * (u₂ - u₃) /
        ((u₂ - u₃) + (u₁ - u₂) * Real.sin (realRootNu u₁ u₂ u₃ u₃ * x) ^ 2) := by
  rw [periodicWaveform1_apply, realRootModulus_eq_zero_of_eq_right, jacobiSn_zero_modulus]

/-- At $d = d_2$ ($u_3 = u_4$ with $u_3 < u_2$), `periodicWaveform3` degenerates to the constant
profile $u_3$. -/
theorem periodicWaveform3_eq_const_of_eq_right {u₁ u₂ u₃ : ℝ} (h : u₃ < u₂) (x : ℝ) :
    periodicWaveform3 u₁ u₂ u₃ u₃ x = u₃ := by
  rw [periodicWaveform3_apply, sub_self, zero_mul, add_zero]
  have hq : (u₂ - u₃) * (u₂ - u₃) / (u₃ - u₂) = -(u₂ - u₃) := by
    rw [div_eq_iff (sub_ne_zero.mpr h.ne)]
    ring
  rw [hq]
  ring

/-- At $d = d_3$ ($u_2 = u_3$ with $u_4 < u_2 < u_1$), the four-real-root elliptic modulus equals
$1$. -/
theorem realRootModulus_eq_one_of_eq_mid {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) :
    realRootModulus u₁ u₂ u₂ u₄ = 1 := by
  rw [realRootModulus_apply]
  have hpos : 0 < (u₁ - u₂) * (u₂ - u₄) := mul_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂)
  exact div_self (Real.sqrt_pos.mpr hpos).ne'

/-- At $d = d_3$ ($u_2 = u_3$), `periodicWaveform3` degenerates to the constant profile $u_2$. -/
theorem periodicWaveform3_eq_const_of_eq_mid (u₁ u₂ u₄ x : ℝ) :
    periodicWaveform3 u₁ u₂ u₂ u₄ x = u₂ := by
  simp [periodicWaveform3_apply]

/-! ### Uniform 1-Lipschitz bounds and $k \to 1^-$ Jacobi degeneration helpers -/

private lemma abs_jacobiSn_sub_le {k : ℝ} (hk : k ^ 2 < 1) (u' u : ℝ) :
    |jacobiSn k u' - jacobiSn k u| ≤ |u' - u| := by
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖jacobiCn k t * jacobiDn k t‖ ≤ 1 := fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hcn : |jacobiCn k t| ≤ 1 := by
      rw [jacobiCn_def]
      exact Real.abs_cos_le_one _
    have hdn : |jacobiDn k t| ≤ 1 := by
      rw [abs_of_nonneg (jacobiDn_nonneg k t)]
      exact jacobiDn_le_one k t
    nlinarith [abs_nonneg (jacobiCn k t), abs_nonneg (jacobiDn k t)]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_jacobiSn hk t).hasDerivWithinAt) hbound
    (Set.mem_univ u) (Set.mem_univ u')
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private lemma abs_jacobiCn_sub_le {k : ℝ} (hk : k ^ 2 < 1) (u' u : ℝ) :
    |jacobiCn k u' - jacobiCn k u| ≤ |u' - u| := by
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖-jacobiSn k t * jacobiDn k t‖ ≤ 1 := fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have hsn : |jacobiSn k t| ≤ 1 := by
      rw [jacobiSn_def]
      exact Real.abs_sin_le_one _
    have hdn : |jacobiDn k t| ≤ 1 := by
      rw [abs_of_nonneg (jacobiDn_nonneg k t)]
      exact jacobiDn_le_one k t
    nlinarith [abs_nonneg (jacobiSn k t), abs_nonneg (jacobiDn k t)]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_jacobiCn hk t).hasDerivWithinAt) hbound
    (Set.mem_univ u) (Set.mem_univ u')
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private lemma tendsto_jacobiSn_comp {α : Type*} {l : Filter α} {k u : α → ℝ} {u₀ : ℝ}
    (hk : Filter.Tendsto k l (nhdsWithin 1 (Set.Iio 1)))
    (hu : Filter.Tendsto u l (nhds u₀)) :
    Filter.Tendsto (fun a ↦ jacobiSn (k a) (u a)) l (nhds (Real.tanh u₀)) := by
  have hksq : ∀ᶠ a in l, k a ^ 2 < 1 := by
    have hmem : Set.Iio (1 : ℝ) ∩ Set.Ioi (-1) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))
    filter_upwards [hk hmem] with a ha
    have h1 : k a < 1 := ha.1
    have h2 : -1 < k a := ha.2
    nlinarith
  have hdiff : Filter.Tendsto (fun a ↦ jacobiSn (k a) (u a) - jacobiSn (k a) u₀) l (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [sub_self] using (hu.sub_const u₀).norm)
    filter_upwards [hksq] with a ha
    simpa only [Real.norm_eq_abs] using abs_jacobiSn_sub_le ha (u a) u₀
  have hbase : Filter.Tendsto (fun a ↦ jacobiSn (k a) u₀) l (nhds (Real.tanh u₀)) :=
    (tendsto_jacobiSn_nhdsLT_one u₀).comp hk
  simpa only [sub_add_cancel, zero_add] using hdiff.add hbase

private lemma tendsto_jacobiCn_comp {α : Type*} {l : Filter α} {k u : α → ℝ} {u₀ : ℝ}
    (hk : Filter.Tendsto k l (nhdsWithin 1 (Set.Iio 1)))
    (hu : Filter.Tendsto u l (nhds u₀)) :
    Filter.Tendsto (fun a ↦ jacobiCn (k a) (u a)) l (nhds (1 / Real.cosh u₀)) := by
  have hksq : ∀ᶠ a in l, k a ^ 2 < 1 := by
    have hmem : Set.Iio (1 : ℝ) ∩ Set.Ioi (-1) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))
    filter_upwards [hk hmem] with a ha
    have h1 : k a < 1 := ha.1
    have h2 : -1 < k a := ha.2
    nlinarith
  have hdiff : Filter.Tendsto (fun a ↦ jacobiCn (k a) (u a) - jacobiCn (k a) u₀) l (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [sub_self] using (hu.sub_const u₀).norm)
    filter_upwards [hksq] with a ha
    simpa only [Real.norm_eq_abs] using abs_jacobiCn_sub_le ha (u a) u₀
  have hbase : Filter.Tendsto (fun a ↦ jacobiCn (k a) u₀) l (nhds (1 / Real.cosh u₀)) :=
    (tendsto_jacobiCn_nhdsLT_one u₀).comp hk
  simpa only [sub_add_cancel, zero_add] using hdiff.add hbase

/-! ### First hyperbolic solitary-wave limit (`solitaryWaveform1`) -/

/-- The first hyperbolic solitary-wave profile at $d = d_3$ ($u_3 \to u_2^-$ with
$u_4 < u_2 < u_1$):
$$U(x) = u_4 + \frac{(u_1 - u_4)(u_2 - u_4)}{(u_2 - u_4) + (u_1 - u_2)\,\tanh^2(\nu x)},
  \qquad \nu = \frac{1}{2}\sqrt{(u_1 - u_2)(u_2 - u_4)}.$$ -/
def solitaryWaveform1 (u₁ u₂ u₄ x : ℝ) : ℝ :=
  u₄ + (u₁ - u₄) * (u₂ - u₄) /
    ((u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2)

theorem solitaryWaveform1_def (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveform1 u₁ u₂ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) /
        ((u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) := by rfl

@[simp, grind =]
theorem solitaryWaveform1_apply (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveform1 u₁ u₂ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) /
        ((u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) := by rfl

/-- `solitaryWaveform1 u₁ u₂ u₄` is an even function of $x$. -/
theorem solitaryWaveform1_neg (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveform1 u₁ u₂ u₄ (-x) = solitaryWaveform1 u₁ u₂ u₄ x := by
  simp [solitaryWaveform1_apply, mul_neg]

/-- For $u_4 < u_2$, the value of `solitaryWaveform1 u₁ u₂ u₄` at $x = 0$ is $u_1$. -/
theorem solitaryWaveform1_zero {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) :
    solitaryWaveform1 u₁ u₂ u₄ 0 = u₁ := by
  have hne : u₂ - u₄ ≠ 0 := sub_ne_zero.mpr h₄₂.ne'
  rw [solitaryWaveform1_apply, mul_zero, Real.tanh_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, mul_div_cancel_right₀ _ hne, add_sub_cancel]

private lemma solitaryWaveform1_denom_pos {u₁ u₂ u₄ : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    0 < (u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 := by
  have h1 : 0 < u₂ - u₄ := sub_pos.mpr h₄₂
  have h2 : 0 ≤ (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 :=
    mul_nonneg (sub_pos.mpr h₂₁).le (sq_nonneg _)
  linarith

/-- For $u_4 < u_2 < u_1$, `solitaryWaveform1 u₁ u₂ u₄` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_solitaryWaveform1 {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) :
    ContDiff ℝ (⊤ : ℕ∞) (solitaryWaveform1 u₁ u₂ u₄) := by
  rw [funext (solitaryWaveform1_apply u₁ u₂ u₄)]
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x)) :=
    Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) :=
    contDiff_const.add (contDiff_const.mul (ht.pow 2))
  exact contDiff_const.add
    (contDiff_const.div hden fun x ↦ (solitaryWaveform1_denom_pos h₄₂ h₂₁ x).ne')

/-- Explicit first derivative of `solitaryWaveform1 u₁ u₂ u₄` for $u_4 < u_2 < u_1$. -/
theorem hasDerivAt_solitaryWaveform1 {u₁ u₂ u₄ : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    HasDerivAt (solitaryWaveform1 u₁ u₂ u₄)
      (-(2 * realRootNu u₁ u₂ u₂ u₄ * (u₁ - u₄) * (u₂ - u₄) * (u₁ - u₂) *
          Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) *
          (1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2)) /
        ((u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) ^ 2) x := by
  have hD : 0 < (u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 :=
    solitaryWaveform1_denom_pos h₄₂ h₂₁ x
  rw [funext (solitaryWaveform1_apply u₁ u₂ u₄)]
  have hlin : HasDerivAt (fun y : ℝ ↦ realRootNu u₁ u₂ u₂ u₄ * y) (realRootNu u₁ u₂ u₂ u₄) x := by
    simpa using (hasDerivAt_id x).const_mul (realRootNu u₁ u₂ u₂ u₄)
  have ht : HasDerivAt (fun y ↦ Real.tanh (realRootNu u₁ u₂ u₂ u₄ * y))
      ((1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) * realRootNu u₁ u₂ u₂ u₄) x := by
    have ht' := (Real.hasDerivAt_tanh (realRootNu u₁ u₂ u₂ u₄ * x)).comp x hlin
    rw [← Real.one_sub_tanh_sq] at ht'
    exact ht'
  have hden : HasDerivAt
      (fun y ↦ (u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * y) ^ 2)
      (0 + (u₁ - u₂) * ((2 : ℕ) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ (2 - 1) *
        ((1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) * realRootNu u₁ u₂ u₂ u₄))) x :=
    (hasDerivAt_const x (u₂ - u₄)).add ((ht.pow 2).const_mul (u₁ - u₂))
  convert (hasDerivAt_const x u₄).add
    ((hasDerivAt_const x ((u₁ - u₄) * (u₂ - u₄))).div hden hD.ne') using 1
  ring

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then `solitaryWaveform1 u₁ u₂ u₄` satisfies the first-order invariant $(U')^2 + Q(U) = d$. -/
theorem isFirstOrderInvariant_solitaryWaveform1 {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsFirstOrderInvariant c b d (solitaryWaveform1 u₁ u₂ u₄) := by
  rw [isFirstOrderInvariant_iff]
  refine ⟨fun x ↦ (hasDerivAt_solitaryWaveform1 h₄₂ h₂₁ x).differentiableAt, fun x ↦ ?_⟩
  rw [← sub_eq_zero, add_sub_assoc, quarticQ_sub_eq_prod_of_satisfiesVietaRelations hV]
  set ν := realRootNu u₁ u₂ u₂ u₄
  set t := Real.tanh (ν * x)
  set D := (u₂ - u₄) + (u₁ - u₂) * t ^ 2
  have hDne : D ≠ 0 := (solitaryWaveform1_denom_pos h₄₂ h₂₁ x).ne'
  have hD_def : D = (u₂ - u₄) + (u₁ - u₂) * t ^ 2 := rfl
  have hν : 4 * ν ^ 2 = (u₁ - u₂) * (u₂ - u₄) :=
    four_mul_realRootNu_sq (mul_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂)).le
  have hd : deriv (solitaryWaveform1 u₁ u₂ u₄) x =
      -(2 * ν * (u₁ - u₄) * (u₂ - u₄) * (u₁ - u₂) * t * (1 - t ^ 2)) / D ^ 2 :=
    (hasDerivAt_solitaryWaveform1 h₄₂ h₂₁ x).deriv
  have hU : solitaryWaveform1 u₁ u₂ u₄ x = u₄ + (u₁ - u₄) * (u₂ - u₄) / D :=
    solitaryWaveform1_apply u₁ u₂ u₄ x
  have hU4 : solitaryWaveform1 u₁ u₂ u₄ x - u₄ = (u₁ - u₄) * (u₂ - u₄) / D := by
    rw [hU, add_sub_cancel_left]
  have hU1 : solitaryWaveform1 u₁ u₂ u₄ x - u₁ = -(u₁ - u₄) * (u₁ - u₂) * t ^ 2 / D := by
    rw [hU, eq_div_iff hDne, sub_mul, add_mul, div_mul_cancel₀ _ hDne]
    linear_combination (u₄ - u₁) * hD_def
  have hU2 : solitaryWaveform1 u₁ u₂ u₄ x - u₂ =
      (u₂ - u₄) * (u₁ - u₂) * (1 - t ^ 2) / D := by
    rw [hU, eq_div_iff hDne, sub_mul, add_mul, div_mul_cancel₀ _ hDne]
    linear_combination (u₄ - u₂) * hD_def
  rw [hd, hU1, hU2, hU4]
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hDne
  apply mul_right_cancel₀ hD4
  rw [zero_mul]
  have h1 : (-(2 * ν * (u₁ - u₄) * (u₂ - u₄) * (u₁ - u₂) * t * (1 - t ^ 2)) / D ^ 2) ^ 2 * D ^ 4 =
      4 * ν ^ 2 *
        ((u₁ - u₄) ^ 2 * (u₂ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * t ^ 2 * (1 - t ^ 2) ^ 2) := by
    rw [div_pow, ← pow_mul, div_mul_cancel₀ _ hD4]
    ring
  have h2 : (-(u₁ - u₄) * (u₁ - u₂) * t ^ 2 / D) * ((u₂ - u₄) * (u₁ - u₂) * (1 - t ^ 2) / D) *
      ((u₂ - u₄) * (u₁ - u₂) * (1 - t ^ 2) / D) * ((u₁ - u₄) * (u₂ - u₄) / D) * D ^ 4 =
      -((u₁ - u₂) * (u₂ - u₄)) *
        ((u₁ - u₄) ^ 2 * (u₂ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * t ^ 2 * (1 - t ^ 2) ^ 2) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      show D * D * D * D = D ^ 4 by ring, div_mul_cancel₀ _ hD4]
    ring
  rw [add_mul, h1, h2]
  linear_combination
    ((u₁ - u₄) ^ 2 * (u₂ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * t ^ 2 * (1 - t ^ 2) ^ 2) * hν

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then `solitaryWaveform1 u₁ u₂ u₄` satisfies the second-order traveling-wave profile ODE
$U'' + 2 U^3 - c U = b$. -/
theorem isTravelingProfile2_solitaryWaveform1 {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsTravelingProfile2 c b (solitaryWaveform1 u₁ u₂ u₄) := by
  have hinv := isFirstOrderInvariant_solitaryWaveform1 h₄₂ h₂₁ hV
  have hc2 : ContDiff ℝ 2 (solitaryWaveform1 u₁ u₂ u₄) :=
    (contDiff_solitaryWaveform1 h₄₂ h₂₁).of_le (by simp)
  have hν : 0 < realRootNu u₁ u₂ u₂ u₄ := realRootNu_pos h₄₂ h₂₁
  have hdense : Dense {x : ℝ | deriv (solitaryWaveform1 u₁ u₂ u₄) x ≠ 0} := by
    refine (dense_compl_singleton (0 : ℝ)).mono fun x hx ↦ ?_
    change deriv (solitaryWaveform1 u₁ u₂ u₄) x ≠ 0
    rw [(hasDerivAt_solitaryWaveform1 h₄₂ h₂₁ x).deriv]
    have hD : 0 < (u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 :=
      solitaryWaveform1_denom_pos h₄₂ h₂₁ x
    have htne : Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ≠ 0 := by
      intro ht0
      have harg : realRootNu u₁ u₂ u₂ u₄ * x = 0 :=
        Real.tanh_strictMono.injective (by simpa using ht0)
      exact hx ((mul_eq_zero.mp harg).resolve_left hν.ne')
    have h1mt : 1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 ≠ 0 := by
      rw [Real.one_sub_tanh_sq]
      exact (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos _))).ne'
    have h14 : u₁ - u₄ ≠ 0 := sub_ne_zero.mpr (h₄₂.trans h₂₁).ne'
    have h24 : u₂ - u₄ ≠ 0 := sub_ne_zero.mpr h₄₂.ne'
    have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr h₂₁.ne'
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hν.ne') h14) h24) h12) htne) h1mt))
      (pow_ne_zero 2 hD.ne')
  exact hinv.isTravelingProfile2_of_dense_deriv_ne_zero hc2 hdense

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then `solitaryWaveform1 u₁ u₂ u₄` satisfies the third-order traveling-wave profile ODE
$U''' + 6 U^2 U' - c U' = 0$. -/
theorem isTravelingProfile3_solitaryWaveform1 {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsTravelingProfile3 c (solitaryWaveform1 u₁ u₂ u₄) :=
  (isTravelingProfile2_solitaryWaveform1 h₄₂ h₂₁ hV).isTravelingProfile3

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then $u(x, t) = U(x - c t)$ with $U = \mathrm{solitaryWaveform1}(u_1, u_2, u_4)$ is a classical
solution of the focusing mKdV equation. -/
theorem isMKdVSolution_solitaryWaveform1 {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsMKdVSolution (travelingWave c (solitaryWaveform1 u₁ u₂ u₄)) :=
  (isTravelingProfile3_solitaryWaveform1 h₄₂ h₂₁ hV).isMKdVSolution

/-- Genuine $d \to d_3^-$ ($u_3 \to u_2^-$) solitary-wave degeneration limit: for $u_4 < u_2 < u_1$
and every $x \in \mathbb{R}$, `periodicWaveform1 u₁ u₂ u₃ u₄ x` converges to
`solitaryWaveform1 u₁ u₂ u₄ x` as $u_3 \to u_2^-$. -/
theorem tendsto_periodicWaveform1_solitaryWaveform1 {u₁ u₂ u₄ : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    Filter.Tendsto (fun u₃ ↦ periodicWaveform1 u₁ u₂ u₃ u₄ x)
      (nhdsWithin u₂ (Set.Iio u₂)) (nhds (solitaryWaveform1 u₁ u₂ u₄ x)) := by
  have hν_cont : Continuous (fun u₃ ↦ realRootNu u₁ u₂ u₃ u₄ * x) := by
    simp only [realRootNu_apply]
    fun_prop
  have hν : Filter.Tendsto (fun u₃ ↦ realRootNu u₁ u₂ u₃ u₄ * x)
      (nhdsWithin u₂ (Set.Iio u₂)) (nhds (realRootNu u₁ u₂ u₂ u₄ * x)) :=
    hν_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hk_cont : ContinuousAt (fun u₃ ↦ realRootModulus u₁ u₂ u₃ u₄) u₂ := by
    simp only [realRootModulus_apply]
    have hden_ne : √((u₁ - u₂) * (u₂ - u₄)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂))).ne'
    exact (by fun_prop : ContinuousAt (fun u₃ ↦ √((u₁ - u₂) * (u₃ - u₄))) u₂).div
      (by fun_prop : ContinuousAt (fun u₃ ↦ √((u₁ - u₃) * (u₂ - u₄))) u₂) hden_ne
  have hk_nhds : Filter.Tendsto (fun u₃ ↦ realRootModulus u₁ u₂ u₃ u₄)
      (nhdsWithin u₂ (Set.Iio u₂)) (nhds 1) := by
    rw [← realRootModulus_eq_one_of_eq_mid h₄₂ h₂₁]
    exact hk_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hk_lt : ∀ᶠ u₃ in nhdsWithin u₂ (Set.Iio u₂), realRootModulus u₁ u₂ u₃ u₄ < 1 := by
    have hmem : Set.Iio u₂ ∩ Set.Ioi u₄ ∈ nhdsWithin u₂ (Set.Iio u₂) :=
      inter_mem_nhdsWithin (Set.Iio u₂) (Ioi_mem_nhds h₄₂)
    filter_upwards [hmem] with u₃ hu₃
    have hsq := realRootModulus_sq_lt_one hu₃.2.le hu₃.1 h₂₁.le
    nlinarith [realRootModulus_nonneg u₁ u₂ u₃ u₄]
  have hk : Filter.Tendsto (fun u₃ ↦ realRootModulus u₁ u₂ u₃ u₄)
      (nhdsWithin u₂ (Set.Iio u₂)) (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk_nhds, hk_lt⟩
  have hsn : Filter.Tendsto
      (fun u₃ ↦ jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x))
      (nhdsWithin u₂ (Set.Iio u₂)) (nhds (Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x))) :=
    tendsto_jacobiSn_comp hk hν
  have hden : Filter.Tendsto
      (fun u₃ ↦ (u₂ - u₄) + (u₁ - u₂) *
        jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2)
      (nhdsWithin u₂ (Set.Iio u₂))
      (nhds ((u₂ - u₄) + (u₁ - u₂) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hsn.pow 2))
  simp only [periodicWaveform1_apply, solitaryWaveform1_apply]
  exact tendsto_const_nhds.add
    (tendsto_const_nhds.div hden (solitaryWaveform1_denom_pos h₄₂ h₂₁ x).ne')

/-! ### Second hyperbolic solitary-wave limit (`solitaryWaveformCosh`, `solitaryWaveformTanh`) -/

/-- The second hyperbolic solitary-wave profile at $d = d_3$, expressed in terms of
$\cosh(2 \nu x)$:
$$U(x) = u_4 + \frac{(u_1 - u_4)(u_2 - u_4)(\cosh(2 \nu x) - 1)}
  {(u_1 - u_4)\cosh(2 \nu x) + (u_1 - 2 u_2 + u_4)}, \qquad
  \nu = \frac{1}{2}\sqrt{(u_1 - u_2)(u_2 - u_4)}.$$ -/
def solitaryWaveformCosh (u₁ u₂ u₄ x : ℝ) : ℝ :=
  u₄ + (u₁ - u₄) * (u₂ - u₄) * (Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x) - 1) /
    ((u₁ - u₄) * Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x) + (u₁ - 2 * u₂ + u₄))

theorem solitaryWaveformCosh_def (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) * (Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x) - 1) /
        ((u₁ - u₄) * Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x) + (u₁ - 2 * u₂ + u₄)) := by rfl

@[simp, grind =]
theorem solitaryWaveformCosh_apply (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) * (Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x) - 1) /
        ((u₁ - u₄) * Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x) + (u₁ - 2 * u₂ + u₄)) := by rfl

/-- The second hyperbolic solitary-wave profile at $d = d_3$, expressed in terms of
$\tanh^2(\nu x)$:
$$U(x) = u_4 + \frac{(u_1 - u_4)(u_2 - u_4)\tanh^2(\nu x)}
  {(u_1 - u_2) + (u_2 - u_4)\tanh^2(\nu x)}, \qquad
  \nu = \frac{1}{2}\sqrt{(u_1 - u_2)(u_2 - u_4)}.$$ -/
def solitaryWaveformTanh (u₁ u₂ u₄ x : ℝ) : ℝ :=
  u₄ + (u₁ - u₄) * (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 /
    ((u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2)

theorem solitaryWaveformTanh_def (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveformTanh u₁ u₂ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 /
        ((u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) := by rfl

@[simp, grind =]
theorem solitaryWaveformTanh_apply (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveformTanh u₁ u₂ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 /
        ((u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) := by rfl

/-- Exact algebraic equivalence between the $\cosh(2 \nu x)$ and $\tanh^2(\nu x)$ forms of the
second hyperbolic solitary-wave profile for all real parameters $(u_1, u_2, u_4, x)$. -/
theorem solitaryWaveformCosh_eq_solitaryWaveformTanh (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ x = solitaryWaveformTanh u₁ u₂ u₄ x := by
  rw [solitaryWaveformCosh_apply, solitaryWaveformTanh_apply]
  congr 1
  set z := realRootNu u₁ u₂ u₂ u₄ * x
  have h2z : 2 * realRootNu u₁ u₂ u₂ u₄ * x = 2 * z := by ring
  rw [h2z]
  have hsinh2 : Real.sinh z ^ 2 = Real.cosh z ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq z]
  have hcosh2 : Real.cosh (2 * z) = 2 * Real.cosh z ^ 2 - 1 := by
    linarith [Real.cosh_two_mul z, hsinh2]
  have hcne : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h2c2 : 2 * Real.cosh z ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hcne)
  have ht : Real.tanh z ^ 2 = (Real.cosh z ^ 2 - 1) / Real.cosh z ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, hsinh2]
  have hnum : (u₁ - u₄) * (u₂ - u₄) * (Real.cosh (2 * z) - 1) =
      (2 * Real.cosh z ^ 2) * ((u₁ - u₄) * (u₂ - u₄) * Real.tanh z ^ 2) := by
    rw [hcosh2, ht]
    field_simp [hcne]
    ring
  have hden : (u₁ - u₄) * Real.cosh (2 * z) + (u₁ - 2 * u₂ + u₄) =
      (2 * Real.cosh z ^ 2) * ((u₁ - u₂) + (u₂ - u₄) * Real.tanh z ^ 2) := by
    rw [hcosh2, ht]
    field_simp [hcne]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ h2c2]

/-- At $\eta = 0$ with $u_4 < u_2 < u_1$, the complex-root ratio parameter reduces to
$\delta = (u_1 - u_2) / (u_2 - u_4)$. -/
theorem complexRootDelta_eta_zero {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) :
    complexRootDelta u₁ u₄ u₂ 0 = (u₁ - u₂) / (u₂ - u₄) := by
  rw [complexRootDelta_apply, zero_pow two_ne_zero, add_zero, add_zero,
    Real.sqrt_sq (sub_pos.mpr h₂₁).le,
    show (u₄ - u₂) ^ 2 = (u₂ - u₄) ^ 2 by ring, Real.sqrt_sq (sub_pos.mpr h₄₂).le]

/-- At $\eta = 0$ with $u_4 < u_2 < u_1$, the complex-root frequency parameter reduces to
$\mu = \sqrt{(u_1 - u_2)(u_2 - u_4)} = 2 \nu$. -/
theorem complexRootMu_eta_zero {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) :
    complexRootMu u₁ u₄ u₂ 0 = √((u₁ - u₂) * (u₂ - u₄)) := by
  rw [complexRootMu_apply, zero_pow two_ne_zero, add_zero, add_zero]
  have hprod : ((u₁ - u₂) ^ 2) * ((u₄ - u₂) ^ 2) = ((u₁ - u₂) * (u₂ - u₄)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (mul_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂)).le]

/-- At $\eta = 0$ with $u_4 < u_2 < u_1$, the complex-root elliptic modulus equals $1$. -/
theorem complexRootModulus_eta_zero {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) :
    complexRootModulus u₁ u₄ u₂ 0 = 1 := by
  rw [complexRootModulus_apply, zero_pow two_ne_zero, add_zero, add_zero, add_zero]
  have hpos : 0 < (u₁ - u₂) * (u₂ - u₄) := mul_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂)
  have hprod : ((u₁ - u₂) ^ 2) * ((u₄ - u₂) ^ 2) = ((u₁ - u₂) * (u₂ - u₄)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq hpos.le,
    show (u₁ - u₂) * (u₄ - u₂) = -((u₁ - u₂) * (u₂ - u₄)) by ring,
    neg_div, div_self hpos.ne']
  norm_num

/-- Genuine $d \to d_3^+$ ($\eta \to 0^+$) solitary-wave degeneration limit: for $u_4 < u_2 < u_1$
(relabeling $u_2 \to u_4$ and $\gamma \to u_2$) and every $x \in \mathbb{R}$,
`periodicWaveform2 u₁ u₄ u₂ η x` converges to `solitaryWaveformCosh u₁ u₂ u₄ x` as
$\eta \to 0^+$. -/
theorem tendsto_periodicWaveform2_solitaryWaveformCosh {u₁ u₂ u₄ : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    Filter.Tendsto (fun η ↦ periodicWaveform2 u₁ u₄ u₂ η x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (solitaryWaveformCosh u₁ u₂ u₄ x)) := by
  have h2ν : 2 * realRootNu u₁ u₂ u₂ u₄ = √((u₁ - u₂) * (u₂ - u₄)) := by
    rw [realRootNu_apply]; ring
  have hδ_cont : ContinuousAt (fun η ↦ complexRootDelta u₁ u₄ u₂ η) 0 := by
    simp only [complexRootDelta_apply]
    have hden_ne : √((u₄ - u₂) ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
      have hpos : 0 < (u₄ - u₂) ^ 2 + (0 : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr hpos).ne'
    exact (by fun_prop : ContinuousAt (fun η ↦ √((u₁ - u₂) ^ 2 + η ^ 2)) 0).div
      (by fun_prop : ContinuousAt (fun η ↦ √((u₄ - u₂) ^ 2 + η ^ 2)) 0) hden_ne
  have hδ : Filter.Tendsto (fun η ↦ complexRootDelta u₁ u₄ u₂ η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((u₁ - u₂) / (u₂ - u₄))) := by
    rw [← complexRootDelta_eta_zero h₄₂ h₂₁]
    exact hδ_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hμ_cont : Continuous (fun η ↦ complexRootMu u₁ u₄ u₂ η * x) := by
    simp only [complexRootMu_apply]
    fun_prop
  have hμ : Filter.Tendsto (fun η ↦ complexRootMu u₁ u₄ u₂ η * x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * realRootNu u₁ u₂ u₂ u₄ * x)) := by
    rw [h2ν, ← complexRootMu_eta_zero h₄₂ h₂₁]
    exact hμ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hk_cont : ContinuousAt (fun η ↦ complexRootModulus u₁ u₄ u₂ η) 0 := by
    simp only [complexRootModulus_apply]
    have hden_ne : √(((u₁ - u₂) ^ 2 + (0 : ℝ) ^ 2) * ((u₄ - u₂) ^ 2 + (0 : ℝ) ^ 2)) ≠ 0 := by
      have hpos : 0 < ((u₁ - u₂) ^ 2 + (0 : ℝ) ^ 2) * ((u₄ - u₂) ^ 2 + (0 : ℝ) ^ 2) :=
        mul_pos (by nlinarith) (by nlinarith)
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hq : ContinuousAt
        (fun η ↦ ((u₁ - u₂) * (u₄ - u₂) + η ^ 2) /
          √(((u₁ - u₂) ^ 2 + η ^ 2) * ((u₄ - u₂) ^ 2 + η ^ 2))) 0 :=
      (by fun_prop : ContinuousAt (fun η ↦ (u₁ - u₂) * (u₄ - u₂) + η ^ 2) 0).div
        (by fun_prop : ContinuousAt
          (fun η ↦ √(((u₁ - u₂) ^ 2 + η ^ 2) * ((u₄ - u₂) ^ 2 + η ^ 2))) 0) hden_ne
    exact ((continuousAt_const.sub hq).div_const 2).sqrt
  have hk_nhds : Filter.Tendsto (fun η ↦ complexRootModulus u₁ u₄ u₂ η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    rw [← complexRootModulus_eta_zero h₄₂ h₂₁]
    exact hk_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hk_lt : ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), complexRootModulus u₁ u₄ u₂ η < 1 := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hsq := complexRootModulus_sq_lt_one (u₁ := u₁) (u₂ := u₄) (γ := u₂) hη
    have hnn : 0 ≤ complexRootModulus u₁ u₄ u₂ η := by
      rw [complexRootModulus_apply]
      exact Real.sqrt_nonneg _
    nlinarith
  have hk : Filter.Tendsto (fun η ↦ complexRootModulus u₁ u₄ u₂ η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk_nhds, hk_lt⟩
  have hcn : Filter.Tendsto
      (fun η ↦ jacobiCn (complexRootModulus u₁ u₄ u₂ η) (complexRootMu u₁ u₄ u₂ η * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x))) :=
    tendsto_jacobiCn_comp hk hμ
  set δ₀ := (u₁ - u₂) / (u₂ - u₄)
  set c := Real.cosh (2 * realRootNu u₁ u₂ u₂ u₄ * x)
  have hc_pos : 0 < c := Real.cosh_pos _
  have hc_ge : 1 ≤ c := Real.one_le_cosh _
  have hδ₀_pos : 0 < δ₀ := div_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂)
  have hden_pos : 0 < (δ₀ + 1) + (δ₀ - 1) * (1 / c) := by
    have h1 : 0 < 1 / c := one_div_pos.mpr hc_pos
    have h2 : 1 / c ≤ 1 := div_le_one_of_le₀ hc_ge hc_pos.le
    rw [show (δ₀ + 1) + (δ₀ - 1) * (1 / c) = δ₀ * (1 + 1 / c) + (1 - 1 / c) by ring]
    nlinarith
  have hnum : Filter.Tendsto
      (fun η ↦ (u₁ - u₄) *
        (1 - jacobiCn (complexRootModulus u₁ u₄ u₂ η) (complexRootMu u₁ u₄ u₂ η * x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((u₁ - u₄) * (1 - 1 / c))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hcn)
  have hden : Filter.Tendsto
      (fun η ↦ (complexRootDelta u₁ u₄ u₂ η + 1) +
        (complexRootDelta u₁ u₄ u₂ η - 1) *
          jacobiCn (complexRootModulus u₁ u₄ u₂ η) (complexRootMu u₁ u₄ u₂ η * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((δ₀ + 1) + (δ₀ - 1) * (1 / c))) :=
    (hδ.add tendsto_const_nhds).add ((hδ.sub tendsto_const_nhds).mul hcn)
  have hlim : Filter.Tendsto (fun η ↦ periodicWaveform2 u₁ u₄ u₂ η x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (u₄ + (u₁ - u₄) * (1 - 1 / c) / ((δ₀ + 1) + (δ₀ - 1) * (1 / c)))) := by
    simp only [periodicWaveform2_apply]
    exact tendsto_const_nhds.add (hnum.div hden hden_pos.ne')
  have heq : u₄ + (u₁ - u₄) * (1 - 1 / c) / ((δ₀ + 1) + (δ₀ - 1) * (1 / c)) =
      solitaryWaveformCosh u₁ u₂ u₄ x := by
    rw [solitaryWaveformCosh_apply]
    congr 1
    have hc : c ≠ 0 := hc_pos.ne'
    have h24 : u₂ - u₄ ≠ 0 := (sub_pos.mpr h₄₂).ne'
    have hscale : (u₂ - u₄) * c ≠ 0 := mul_ne_zero h24 hc
    have hnum_eq : (u₁ - u₄) * (u₂ - u₄) * (c - 1) =
        ((u₂ - u₄) * c) * ((u₁ - u₄) * (1 - 1 / c)) := by
      field_simp [hc]
    have hden_eq : (u₁ - u₄) * c + (u₁ - 2 * u₂ + u₄) =
        ((u₂ - u₄) * c) * ((δ₀ + 1) + (δ₀ - 1) * (1 / c)) := by
      dsimp only [δ₀]
      field_simp [hc, h24]
      ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hscale]
  rwa [heq] at hlim

/-- `solitaryWaveformCosh u₁ u₂ u₄` is an even function of $x$. -/
theorem solitaryWaveformCosh_neg (u₁ u₂ u₄ x : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ (-x) = solitaryWaveformCosh u₁ u₂ u₄ x := by
  simp [solitaryWaveformCosh_apply, mul_neg]

/-- The value of `solitaryWaveformCosh u₁ u₂ u₄` at $x = 0$ is $u_4$. -/
theorem solitaryWaveformCosh_zero (u₁ u₂ u₄ : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ 0 = u₄ := by
  simp [solitaryWaveformCosh_apply]

private lemma solitaryWaveformTanh_denom_pos {u₁ u₂ u₄ : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    0 < (u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 := by
  have h1 : 0 < u₁ - u₂ := sub_pos.mpr h₂₁
  have h2 : 0 ≤ (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 :=
    mul_nonneg (sub_pos.mpr h₄₂).le (sq_nonneg _)
  linarith

/-- For $u_4 < u_2 < u_1$, the hyperbolic solitary wave `solitaryWaveformCosh u₁ u₂ u₄` takes
values in $[u_4, u_2)$ for all $x \in \mathbb{R}$. -/
theorem solitaryWaveformCosh_mem_Ico {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ x ∈ Set.Ico u₄ u₂ := by
  rw [solitaryWaveformCosh_eq_solitaryWaveformTanh, solitaryWaveformTanh_apply, Set.mem_Ico]
  set t := Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x)
  set D := (u₁ - u₂) + (u₂ - u₄) * t ^ 2
  have h12 : 0 < u₁ - u₂ := sub_pos.mpr h₂₁
  have h24 : 0 < u₂ - u₄ := sub_pos.mpr h₄₂
  have h14 : 0 < u₁ - u₄ := sub_pos.mpr (h₄₂.trans h₂₁)
  have hD : 0 < D := solitaryWaveformTanh_denom_pos h₄₂ h₂₁ x
  have h1mt : 0 < 1 - t ^ 2 := by
    rw [Real.one_sub_tanh_sq]
    positivity
  constructor
  · rw [le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg (mul_nonneg h14.le h24.le) (sq_nonneg t)) hD.le
  · rw [← sub_pos]
    have hdiff : u₂ - (u₄ + (u₁ - u₄) * (u₂ - u₄) * t ^ 2 / D) =
        (u₁ - u₂) * (u₂ - u₄) * (1 - t ^ 2) / D := by
      rw [eq_div_iff hD.ne', sub_mul, add_mul, div_mul_cancel₀ _ hD.ne']
      ring
    rw [hdiff]
    positivity

/-- For $u_4 < u_2 < u_1$, `solitaryWaveformCosh u₁ u₂ u₄ x` lies in $[u_4, u_2]$ for all
$x \in \mathbb{R}$. -/
theorem solitaryWaveformCosh_mem_Icc {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    solitaryWaveformCosh u₁ u₂ u₄ x ∈ Set.Icc u₄ u₂ :=
  Set.Ico_subset_Icc_self (solitaryWaveformCosh_mem_Ico h₄₂ h₂₁ x)

/-- For $u_4 < u_2 < u_1$, `solitaryWaveformCosh u₁ u₂ u₄` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_solitaryWaveformCosh {u₁ u₂ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) :
    ContDiff ℝ (⊤ : ℕ∞) (solitaryWaveformCosh u₁ u₂ u₄) := by
  have hfun : solitaryWaveformCosh u₁ u₂ u₄ = solitaryWaveformTanh u₁ u₂ u₄ :=
    funext (solitaryWaveformCosh_eq_solitaryWaveformTanh u₁ u₂ u₄)
  rw [hfun, funext (solitaryWaveformTanh_apply u₁ u₂ u₄)]
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x)) :=
    Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)
  have hnum : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (u₁ - u₄) * (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) :=
    contDiff_const.mul (ht.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) :=
    contDiff_const.add (contDiff_const.mul (ht.pow 2))
  exact contDiff_const.add
    (hnum.div hden fun x ↦ (solitaryWaveformTanh_denom_pos h₄₂ h₂₁ x).ne')

/-- Explicit first derivative of `solitaryWaveformCosh u₁ u₂ u₄` for $u_4 < u_2 < u_1$. -/
theorem hasDerivAt_solitaryWaveformCosh {u₁ u₂ u₄ : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (x : ℝ) :
    HasDerivAt (solitaryWaveformCosh u₁ u₂ u₄)
      (2 * realRootNu u₁ u₂ u₂ u₄ * (u₁ - u₄) * (u₁ - u₂) * (u₂ - u₄) *
          Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) *
          (1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) /
        ((u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) ^ 2) x := by
  have hD : 0 < (u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 :=
    solitaryWaveformTanh_denom_pos h₄₂ h₂₁ x
  have hfun : solitaryWaveformCosh u₁ u₂ u₄ =
      fun y ↦ u₁ - (u₁ - u₄) * (u₁ - u₂) /
        ((u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * y) ^ 2) := by
    ext y
    rw [solitaryWaveformCosh_eq_solitaryWaveformTanh, solitaryWaveformTanh_apply]
    have hDy : (u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * y) ^ 2 ≠ 0 :=
      (solitaryWaveformTanh_denom_pos h₄₂ h₂₁ y).ne'
    field_simp [hDy]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ realRootNu u₁ u₂ u₂ u₄ * y) (realRootNu u₁ u₂ u₂ u₄) x := by
    simpa using (hasDerivAt_id x).const_mul (realRootNu u₁ u₂ u₂ u₄)
  have ht : HasDerivAt (fun y ↦ Real.tanh (realRootNu u₁ u₂ u₂ u₄ * y))
      ((1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) * realRootNu u₁ u₂ u₂ u₄) x := by
    have ht' := (Real.hasDerivAt_tanh (realRootNu u₁ u₂ u₂ u₄ * x)).comp x hlin
    rw [← Real.one_sub_tanh_sq] at ht'
    exact ht'
  have hden : HasDerivAt
      (fun y ↦ (u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * y) ^ 2)
      (0 + (u₂ - u₄) * ((2 : ℕ) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ (2 - 1) *
        ((1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2) * realRootNu u₁ u₂ u₂ u₄))) x :=
    (hasDerivAt_const x (u₁ - u₂)).add ((ht.pow 2).const_mul (u₂ - u₄))
  convert (hasDerivAt_const x u₁).sub
    ((hasDerivAt_const x ((u₁ - u₄) * (u₁ - u₂))).div hden hD.ne') using 1
  ring

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then `solitaryWaveformCosh u₁ u₂ u₄` satisfies the first-order invariant $(U')^2 + Q(U) = d$. -/
theorem isFirstOrderInvariant_solitaryWaveformCosh {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsFirstOrderInvariant c b d (solitaryWaveformCosh u₁ u₂ u₄) := by
  rw [isFirstOrderInvariant_iff]
  refine ⟨fun x ↦ (hasDerivAt_solitaryWaveformCosh h₄₂ h₂₁ x).differentiableAt, fun x ↦ ?_⟩
  rw [← sub_eq_zero, add_sub_assoc, quarticQ_sub_eq_prod_of_satisfiesVietaRelations hV]
  set ν := realRootNu u₁ u₂ u₂ u₄
  set t := Real.tanh (ν * x)
  set D := (u₁ - u₂) + (u₂ - u₄) * t ^ 2
  have hDne : D ≠ 0 := (solitaryWaveformTanh_denom_pos h₄₂ h₂₁ x).ne'
  have hD_def : D = (u₁ - u₂) + (u₂ - u₄) * t ^ 2 := rfl
  have hν : 4 * ν ^ 2 = (u₁ - u₂) * (u₂ - u₄) :=
    four_mul_realRootNu_sq (mul_pos (sub_pos.mpr h₂₁) (sub_pos.mpr h₄₂)).le
  have hd : deriv (solitaryWaveformCosh u₁ u₂ u₄) x =
      2 * ν * (u₁ - u₄) * (u₁ - u₂) * (u₂ - u₄) * t * (1 - t ^ 2) / D ^ 2 :=
    (hasDerivAt_solitaryWaveformCosh h₄₂ h₂₁ x).deriv
  have hU : solitaryWaveformCosh u₁ u₂ u₄ x = u₄ + (u₁ - u₄) * (u₂ - u₄) * t ^ 2 / D := by
    rw [solitaryWaveformCosh_eq_solitaryWaveformTanh, solitaryWaveformTanh_apply]
  have hU4 : solitaryWaveformCosh u₁ u₂ u₄ x - u₄ = (u₁ - u₄) * (u₂ - u₄) * t ^ 2 / D := by
    rw [hU, add_sub_cancel_left]
  have hU1 : solitaryWaveformCosh u₁ u₂ u₄ x - u₁ = -(u₁ - u₄) * (u₁ - u₂) / D := by
    rw [hU, eq_div_iff hDne, sub_mul, add_mul, div_mul_cancel₀ _ hDne]
    linear_combination (u₄ - u₁) * hD_def
  have hU2 : solitaryWaveformCosh u₁ u₂ u₄ x - u₂ =
      -(u₁ - u₂) * (u₂ - u₄) * (1 - t ^ 2) / D := by
    rw [hU, eq_div_iff hDne, sub_mul, add_mul, div_mul_cancel₀ _ hDne]
    linear_combination (u₄ - u₂) * hD_def
  rw [hd, hU1, hU2, hU4]
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hDne
  apply mul_right_cancel₀ hD4
  rw [zero_mul]
  have h1 : (2 * ν * (u₁ - u₄) * (u₁ - u₂) * (u₂ - u₄) * t * (1 - t ^ 2) / D ^ 2) ^ 2 * D ^ 4 =
      4 * ν ^ 2 *
        ((u₁ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * (u₂ - u₄) ^ 2 * t ^ 2 * (1 - t ^ 2) ^ 2) := by
    rw [div_pow, ← pow_mul, div_mul_cancel₀ _ hD4]
    ring
  have h2 : (-(u₁ - u₄) * (u₁ - u₂) / D) * (-(u₁ - u₂) * (u₂ - u₄) * (1 - t ^ 2) / D) *
      (-(u₁ - u₂) * (u₂ - u₄) * (1 - t ^ 2) / D) * ((u₁ - u₄) * (u₂ - u₄) * t ^ 2 / D) * D ^ 4 =
      -((u₁ - u₂) * (u₂ - u₄)) *
        ((u₁ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * (u₂ - u₄) ^ 2 * t ^ 2 * (1 - t ^ 2) ^ 2) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      show D * D * D * D = D ^ 4 by ring, div_mul_cancel₀ _ hD4]
    ring
  rw [add_mul, h1, h2]
  linear_combination
    ((u₁ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * (u₂ - u₄) ^ 2 * t ^ 2 * (1 - t ^ 2) ^ 2) * hν

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then `solitaryWaveformCosh u₁ u₂ u₄` satisfies the second-order traveling-wave profile ODE
$U'' + 2 U^3 - c U = b$. -/
theorem isTravelingProfile2_solitaryWaveformCosh {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsTravelingProfile2 c b (solitaryWaveformCosh u₁ u₂ u₄) := by
  have hinv := isFirstOrderInvariant_solitaryWaveformCosh h₄₂ h₂₁ hV
  have hc2 : ContDiff ℝ 2 (solitaryWaveformCosh u₁ u₂ u₄) :=
    (contDiff_solitaryWaveformCosh h₄₂ h₂₁).of_le (by simp)
  have hν : 0 < realRootNu u₁ u₂ u₂ u₄ := realRootNu_pos h₄₂ h₂₁
  have hdense : Dense {x : ℝ | deriv (solitaryWaveformCosh u₁ u₂ u₄) x ≠ 0} := by
    refine (dense_compl_singleton (0 : ℝ)).mono fun x hx ↦ ?_
    change deriv (solitaryWaveformCosh u₁ u₂ u₄) x ≠ 0
    rw [(hasDerivAt_solitaryWaveformCosh h₄₂ h₂₁ x).deriv]
    have hD : 0 < (u₁ - u₂) + (u₂ - u₄) * Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 :=
      solitaryWaveformTanh_denom_pos h₄₂ h₂₁ x
    have htne : Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ≠ 0 := by
      intro ht0
      have harg : realRootNu u₁ u₂ u₂ u₄ * x = 0 :=
        Real.tanh_strictMono.injective (by simpa using ht0)
      exact hx ((mul_eq_zero.mp harg).resolve_left hν.ne')
    have h1mt : 1 - Real.tanh (realRootNu u₁ u₂ u₂ u₄ * x) ^ 2 ≠ 0 := by
      rw [Real.one_sub_tanh_sq]
      exact (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos _))).ne'
    have h14 : u₁ - u₄ ≠ 0 := sub_ne_zero.mpr (h₄₂.trans h₂₁).ne'
    have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr h₂₁.ne'
    have h24 : u₂ - u₄ ≠ 0 := sub_ne_zero.mpr h₄₂.ne'
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hν.ne') h14) h12) h24) htne) h1mt)
      (pow_ne_zero 2 hD.ne')
  exact hinv.isTravelingProfile2_of_dense_deriv_ne_zero hc2 hdense

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then `solitaryWaveformCosh u₁ u₂ u₄` satisfies the third-order traveling-wave profile ODE
$U''' + 6 U^2 U' - c U' = 0$. -/
theorem isTravelingProfile3_solitaryWaveformCosh {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsTravelingProfile3 c (solitaryWaveformCosh u₁ u₂ u₄) :=
  (isTravelingProfile2_solitaryWaveformCosh h₄₂ h₂₁ hV).isTravelingProfile3

/-- If $(u_1, u_2, u_2, u_4)$ with $u_4 < u_2 < u_1$ satisfy the Vieta relations for $(c, b, d)$,
then $u(x, t) = U(x - c t)$ with $U = \mathrm{solitaryWaveformCosh}(u_1, u_2, u_4)$ is a classical
solution of the focusing mKdV equation. -/
theorem isMKdVSolution_solitaryWaveformCosh {u₁ u₂ u₄ c b d : ℝ}
    (h₄₂ : u₄ < u₂) (h₂₁ : u₂ < u₁) (hV : SatisfiesVietaRelations u₁ u₂ u₂ u₄ c b d) :
    IsMKdVSolution (travelingWave c (solitaryWaveformCosh u₁ u₂ u₄)) :=
  (isTravelingProfile3_solitaryWaveformCosh h₄₂ h₂₁ hV).isMKdVSolution

/-! ### Two-parameter instability-cascade family -/

/-- The ratio parameter $\delta(\kappa, \epsilon)$ of the two-parameter instability-cascade
family, obtained from `complexRootDelta` with $u_1' = -\kappa + \epsilon$, $u_2' = \kappa$,
$\gamma = -\epsilon / 2$, and $\eta = \sqrt{1 - \kappa^2}$. -/
def cascadeDelta (κ ε : ℝ) : ℝ :=
  complexRootDelta (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2)

theorem cascadeDelta_def (κ ε : ℝ) :
    cascadeDelta κ ε = complexRootDelta (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) := by rfl

@[simp, grind =]
theorem cascadeDelta_apply (κ ε : ℝ) :
    cascadeDelta κ ε = complexRootDelta (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) := by rfl

/-- The frequency parameter $\mu(\kappa, \epsilon)$ of the two-parameter instability-cascade
family. -/
def cascadeMu (κ ε : ℝ) : ℝ :=
  complexRootMu (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2)

theorem cascadeMu_def (κ ε : ℝ) :
    cascadeMu κ ε = complexRootMu (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) := by rfl

@[simp, grind =]
theorem cascadeMu_apply (κ ε : ℝ) :
    cascadeMu κ ε = complexRootMu (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) := by rfl

/-- The elliptic modulus $k(\kappa, \epsilon)$ of the two-parameter instability-cascade family. -/
def cascadeModulus (κ ε : ℝ) : ℝ :=
  complexRootModulus (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2)

theorem cascadeModulus_def (κ ε : ℝ) :
    cascadeModulus κ ε = complexRootModulus (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) := by rfl

@[simp, grind =]
theorem cascadeModulus_apply (κ ε : ℝ) :
    cascadeModulus κ ε = complexRootModulus (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) := by rfl

/-- The two-parameter instability-cascade periodic traveling-wave profile
$$U(x) = \kappa + \frac{(-2 \kappa + \epsilon)(1 - \mathrm{cn}(\mu x, k))}
  {(1 + \delta) + (\delta - 1)\,\mathrm{cn}(\mu x, k)},$$
obtained by specializing `periodicWaveform2` to $u_1' = -\kappa + \epsilon$, $u_2' = \kappa$,
$\gamma = -\epsilon / 2$, and $\eta = \sqrt{1 - \kappa^2}$. -/
def cascadeWaveform (κ ε x : ℝ) : ℝ :=
  periodicWaveform2 (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) x

theorem cascadeWaveform_def (κ ε x : ℝ) :
    cascadeWaveform κ ε x = periodicWaveform2 (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) x := by rfl

@[simp, grind =]
theorem cascadeWaveform_apply (κ ε x : ℝ) :
    cascadeWaveform κ ε x = periodicWaveform2 (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2) x := by rfl

/-- Explicit radical formula for `cascadeDelta κ ε` when $\kappa^2 \le 1$:
$$\delta = \frac{\sqrt{(\kappa - \frac{3}{2}\epsilon)^2 + 1 - \kappa^2}}
  {\sqrt{(\kappa + \frac{\epsilon}{2})^2 + 1 - \kappa^2}}.$$ -/
theorem cascadeDelta_eq {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (ε : ℝ) :
    cascadeDelta κ ε =
      √((κ - 3 * ε / 2) ^ 2 + (1 - κ ^ 2)) / √((κ + ε / 2) ^ 2 + (1 - κ ^ 2)) := by
  rw [cascadeDelta_apply, complexRootDelta_apply, Real.sq_sqrt (sub_nonneg.mpr hκ)]
  congr 2 <;> ring

/-- Explicit nested-radical formula for `cascadeMu κ ε` when $\kappa^2 \le 1$:
$$\mu = \sqrt[4]{\Big[\Big(\kappa - \frac{3}{2}\epsilon\Big)^2 + 1 - \kappa^2\Big]
  \Big[\Big(\kappa + \frac{\epsilon}{2}\Big)^2 + 1 - \kappa^2\Big]}.$$ -/
theorem cascadeMu_eq {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (ε : ℝ) :
    cascadeMu κ ε =
      √(√(((κ - 3 * ε / 2) ^ 2 + (1 - κ ^ 2)) * ((κ + ε / 2) ^ 2 + (1 - κ ^ 2)))) := by
  rw [cascadeMu_apply, complexRootMu_apply, Real.sq_sqrt (sub_nonneg.mpr hκ)]
  congr 2
  ring

/-- Exact squared-modulus identity for the two-parameter instability-cascade family when
$\kappa^2 < 1$:
$$2 k^2 = 1 - \frac{(\kappa + \frac{\epsilon}{2})(-\kappa + \frac{3}{2}\epsilon) + (1 - \kappa^2)}
  {\mu^2}.$$ -/
theorem two_mul_cascadeModulus_sq {κ : ℝ} (hκ : κ ^ 2 < 1) (ε : ℝ) :
    2 * cascadeModulus κ ε ^ 2 =
      1 - ((κ + ε / 2) * (-κ + 3 * ε / 2) + (1 - κ ^ 2)) / cascadeMu κ ε ^ 2 := by
  rw [cascadeModulus_apply, two_mul_complexRootModulus_sq, cascadeMu_apply, complexRootMu_sq,
    Real.sq_sqrt (sub_pos.mpr hκ).le]
  congr 2
  ring

/-- Explicit Jacobi $\mathrm{cn}$ form of `cascadeWaveform`. -/
theorem cascadeWaveform_eq_jacobiCn (κ ε x : ℝ) :
    cascadeWaveform κ ε x =
      κ + (-2 * κ + ε) * (1 - jacobiCn (cascadeModulus κ ε) (cascadeMu κ ε * x)) /
        ((1 + cascadeDelta κ ε) +
          (cascadeDelta κ ε - 1) * jacobiCn (cascadeModulus κ ε) (cascadeMu κ ε * x)) := by
  rw [cascadeWaveform_apply, periodicWaveform2_apply, cascadeDelta_apply,
    cascadeMu_apply, cascadeModulus_apply]
  ring

/-- At $\epsilon = 0$ with $\kappa^2 \le 1$, the cascade ratio parameter equals $1$. -/
theorem cascadeDelta_zero_right {κ : ℝ} (hκ : κ ^ 2 ≤ 1) :
    cascadeDelta κ 0 = 1 := by
  rw [cascadeDelta_eq hκ]
  have h1 : (κ - 3 * 0 / 2) ^ 2 + (1 - κ ^ 2) = 1 := by ring
  have h2 : (κ + 0 / 2) ^ 2 + (1 - κ ^ 2) = 1 := by ring
  rw [h1, h2]
  norm_num

/-- At $\epsilon = 0$ with $\kappa^2 \le 1$, the cascade frequency parameter equals $1$. -/
theorem cascadeMu_zero_right {κ : ℝ} (hκ : κ ^ 2 ≤ 1) :
    cascadeMu κ 0 = 1 := by
  rw [cascadeMu_eq hκ]
  have h1 : (κ - 3 * 0 / 2) ^ 2 + (1 - κ ^ 2) = 1 := by ring
  have h2 : (κ + 0 / 2) ^ 2 + (1 - κ ^ 2) = 1 := by ring
  rw [h1, h2]
  norm_num

/-- At $\epsilon = 0$ with $0 \le \kappa$ and $\kappa^2 \le 1$, the cascade elliptic modulus equals
$\kappa$. -/
theorem cascadeModulus_zero_right {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ^ 2 ≤ 1) :
    cascadeModulus κ 0 = κ := by
  rw [cascadeModulus_apply, complexRootModulus_apply, Real.sq_sqrt (sub_nonneg.mpr hκ1)]
  have hnum : (-κ + 0 - -0 / 2) * (κ - -0 / 2) + (1 - κ ^ 2) = 1 - 2 * κ ^ 2 := by ring
  have hden : ((-κ + 0 - -0 / 2) ^ 2 + (1 - κ ^ 2)) * ((κ - -0 / 2) ^ 2 + (1 - κ ^ 2)) = 1 := by
    ring
  rw [hnum, hden, Real.sqrt_one, div_one, show (1 - (1 - 2 * κ ^ 2)) / 2 = κ ^ 2 by ring,
    Real.sqrt_sq hκ0]

/-- At $\epsilon = 0$ with $\kappa^2 < 1$, `cascadeWaveform κ 0` reduces identically to the cnoidal
wave `cnoidalWave κ`. -/
theorem cascadeWaveform_zero_right {κ : ℝ} (hκ : κ ^ 2 < 1) (x : ℝ) :
    cascadeWaveform κ 0 x = cnoidalWave κ x := by
  rw [cascadeWaveform_apply, periodicWaveform2_apply, ← cascadeDelta_apply, ← cascadeMu_apply,
    ← cascadeModulus_apply, cascadeDelta_zero_right hκ.le, cascadeMu_zero_right hκ.le, one_mul,
    cnoidalWave_apply]
  have hmod : cascadeModulus κ 0 = |κ| := by
    rw [cascadeModulus_apply, complexRootModulus_apply, Real.sq_sqrt (sub_pos.mpr hκ).le]
    have hnum : (-κ + 0 - -0 / 2) * (κ - -0 / 2) + (1 - κ ^ 2) = 1 - 2 * κ ^ 2 := by ring
    have hden : ((-κ + 0 - -0 / 2) ^ 2 + (1 - κ ^ 2)) * ((κ - -0 / 2) ^ 2 + (1 - κ ^ 2)) = 1 := by
      ring
    rw [hnum, hden, Real.sqrt_one, div_one, show (1 - (1 - 2 * κ ^ 2)) / 2 = κ ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
  have hcn : jacobiCn (cascadeModulus κ 0) x = jacobiCn κ x := by
    rw [hmod]
    rcases abs_cases κ with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs]
    · rw [habs, jacobiCn_neg_modulus]
  rw [hcn]
  ring

/-- The complex-root Vieta relations for the two-parameter instability-cascade family
$(u_1', u_2', \gamma, \eta) = (-\kappa + \epsilon, \kappa, -\epsilon / 2, \sqrt{1 - \kappa^2})$
when $\kappa^2 \le 1$. -/
theorem satisfiesComplexVietaRelations_cascade {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (ε : ℝ) :
    SatisfiesComplexVietaRelations (-κ + ε) κ (-ε / 2) √(1 - κ ^ 2)
      (2 * κ ^ 2 - 1 - κ * ε + 3 * ε ^ 2 / 4)
      (ε * (1 - κ * ε + ε ^ 2 / 4) / 2)
      (κ * (κ - ε) * (1 - κ ^ 2 + ε ^ 2 / 4)) := by
  rw [satisfiesComplexVietaRelations_iff, Real.sq_sqrt (sub_nonneg.mpr hκ)]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- For $\kappa^2 < 1$ and any $\epsilon \in \mathbb{R}$, `cascadeWaveform κ ε` satisfies the
first-order traveling-wave invariant $(U')^2 + Q(U) = d$. -/
theorem isFirstOrderInvariant_cascadeWaveform {κ : ℝ} (hκ : κ ^ 2 < 1) (ε : ℝ) :
    IsFirstOrderInvariant
      (2 * κ ^ 2 - 1 - κ * ε + 3 * ε ^ 2 / 4)
      (ε * (1 - κ * ε + ε ^ 2 / 4) / 2)
      (κ * (κ - ε) * (1 - κ ^ 2 + ε ^ 2 / 4))
      (cascadeWaveform κ ε) :=
  isFirstOrderInvariant_periodicWaveform2 (Real.sqrt_pos.mpr (sub_pos.mpr hκ))
    (satisfiesComplexVietaRelations_cascade hκ.le ε)

/-- For $\kappa^2 < 1$ and any $\epsilon \in \mathbb{R}$, `cascadeWaveform κ ε` satisfies the
second-order traveling-wave profile ODE $U'' + 2 U^3 - c U = b$. -/
theorem isTravelingProfile2_cascadeWaveform {κ : ℝ} (hκ : κ ^ 2 < 1) (ε : ℝ) :
    IsTravelingProfile2
      (2 * κ ^ 2 - 1 - κ * ε + 3 * ε ^ 2 / 4)
      (ε * (1 - κ * ε + ε ^ 2 / 4) / 2)
      (cascadeWaveform κ ε) :=
  isTravelingProfile2_periodicWaveform2 (Real.sqrt_pos.mpr (sub_pos.mpr hκ))
    (satisfiesComplexVietaRelations_cascade hκ.le ε)

/-- For $\kappa^2 < 1$ and any $\epsilon \in \mathbb{R}$, `cascadeWaveform κ ε` satisfies the
third-order traveling-wave profile ODE $U''' + 6 U^2 U' - c U' = 0$. -/
theorem isTravelingProfile3_cascadeWaveform {κ : ℝ} (hκ : κ ^ 2 < 1) (ε : ℝ) :
    IsTravelingProfile3
      (2 * κ ^ 2 - 1 - κ * ε + 3 * ε ^ 2 / 4)
      (cascadeWaveform κ ε) :=
  isTravelingProfile3_periodicWaveform2 (Real.sqrt_pos.mpr (sub_pos.mpr hκ))
    (satisfiesComplexVietaRelations_cascade hκ.le ε)

/-- For $\kappa^2 < 1$ and any $\epsilon \in \mathbb{R}$, the traveling wave
$u(x, t) = U(x - c t)$ generated by `cascadeWaveform κ ε` is a classical solution of the focusing
mKdV equation. -/
theorem isMKdVSolution_cascadeWaveform {κ : ℝ} (hκ : κ ^ 2 < 1) (ε : ℝ) :
    IsMKdVSolution
      (travelingWave (2 * κ ^ 2 - 1 - κ * ε + 3 * ε ^ 2 / 4) (cascadeWaveform κ ε)) :=
  isMKdVSolution_periodicWaveform2 (Real.sqrt_pos.mpr (sub_pos.mpr hκ))
    (satisfiesComplexVietaRelations_cascade hκ.le ε)

/-- Explicit counterexample showing that replacing $(\kappa + \epsilon / 2)$ by
$(\kappa - \epsilon / 2)$ in the elliptic-modulus formula for the two-parameter cascade family
fails at $\kappa = 1/2 \in (0, 1)$, $\epsilon = 1/2 \in (0, 2 \kappa)$. -/
theorem cascadeModulus_tex734_counterexample :
    let κ : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    (0 < κ ∧ κ < 1 ∧ 0 < ε ∧ ε < 2 * κ) ∧
      2 * cascadeModulus κ ε ^ 2 ≠
        1 - ((κ - ε / 2) * (-κ + 3 * ε / 2) + (1 - κ ^ 2)) / cascadeMu κ ε ^ 2 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hκ : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  rw [two_mul_cascadeModulus_sq hκ (1 / 2)]
  have hμ : 0 < cascadeMu (1 / 2) (1 / 2) :=
    complexRootMu_pos (Real.sqrt_pos.mpr (sub_pos.mpr hκ))
  have hμ2 : cascadeMu (1 / 2) (1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hμ.ne'
  intro heq
  have hfrac :
      ((1 / 2 + (1 / 2 : ℝ) / 2) * (-(1 / 2) + 3 * (1 / 2) / 2) + (1 - (1 / 2) ^ 2)) /
          cascadeMu (1 / 2) (1 / 2) ^ 2 =
        ((1 / 2 - (1 / 2 : ℝ) / 2) * (-(1 / 2) + 3 * (1 / 2) / 2) + (1 - (1 / 2) ^ 2)) /
          cascadeMu (1 / 2) (1 / 2) ^ 2 := by
    linarith
  have hnum := (div_left_inj₀ hμ2).mp hfrac
  norm_num at hnum

end Papers.arxiv_2501_15621

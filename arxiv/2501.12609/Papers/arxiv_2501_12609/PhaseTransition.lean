module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuji Watanabe, "The BCS-Bogoliubov gap
   equation with external magnetic field and the first-order phase transition",
   arXiv:2501.12609, https://arxiv.org/abs/2501.12609, DOI:
   https://doi.org/10.1088/1751-8121/ada743. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12609.GapSolution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Entropy Gap and First-Order Superconducting Phase Transition in a Magnetic Field

Continuity of the grand potential across the critical-field curve $H = H_c(T)$, explicit strip
integral representation of the entropy gap $\Delta S = -\partial_T^- \Psi(T, H_c(T))$, strict
negativity $\Delta S < 0$ for strictly increasing density of states when $0 < H_c(T)$ (first-order
phase transition), vanishing of the entropy gap at zero external magnetic field $(T, H) =
(\tau_1, 0)$, and concrete intended-domain witnesses under standard Lean axioms.

## Main declarations

* **Grand potential along the gap solution and entropy gap**:
  `superGrandPotentialSol`, `psiSol`, `stripIntegralDiff`, `entropyGapFormula`, `entropyGap`.
* **Boundary vanishing and box continuity**:
  `psiSol_at_criticalField`, `psiSol_eq_zero_of_criticalField_le`,
  `continuousOn_normalGrandPotential_box`, `continuousOn_superGrandPotentialSol_box`,
  `continuousOn_psiSol_box`.
* **Boundary-strip integral identities and sign**:
  `stripIntegralDiff_zero`, `stripIntegralDiff_const_dos`,
  `stripIntegralDiff_eq_left_integral`, `stripIntegralDiff_neg`.
* **One-sided temperature derivatives, entropy gap formula, and first-order phase transition**:
  `hasDerivWithinAt_psiSol_Iic_criticalField`, `hasDerivWithinAt_psiSol_Ici_criticalField`,
  `entropyGap_eq_formula`, `entropyGap_eq_zero_of_const_dos`, `entropyGap_neg`,
  `firstOrder_phase_transition_box`, `entropyGap_at_criticalTemp`,
  `sampleGPParams_firstOrder_phase_transition`, `freeElectronGPParams`,
  `freeElectronGPParams_firstOrder_phase_transition`.

## Source correspondence

Corresponds to `shuji-watanabe.TEX` (`arXiv:2501.12609`),
Section 5 (`lines 678–745`):
* Vanishing $\Psi(T, H_c(T)) = 0$ and continuity on $[T_0, \tau_1] \times [0, 1.24\,T_0/\mu_B]$
  (`lines 680–684`): `psiSol_at_criticalField`, `continuousOn_superGrandPotentialSol_box`,
  `continuousOn_psiSol_box`.
* Explicit entropy gap formula (`lines 686–708`), constant-DOS vanishing (`line 710`), and strip
  inequality (`lines 710–716`): `stripIntegralDiff`, `entropyGapFormula`, `entropyGap`,
  `entropyGap_eq_formula`, `entropyGap_eq_zero_of_const_dos`, `stripIntegralDiff_neg`.
* Main Theorem (`lines 727–740`) and zero-field Remark (`lines 742–744`): `entropyGap_neg`,
  `firstOrder_phase_transition_box`, `entropyGap_at_criticalTemp`.

## Formalization Notes

* Because $\Delta(t, H_c(T)) = 0$ and $\Psi(t, H_c(T)) = 0$ in the normal phase $t \ge T$, the
  right derivative $\partial_T^+ \Psi(T, H_c(T)) = 0$ (`hasDerivWithinAt_psiSol_Ici_criticalField`),
  while the superconducting-state entropy approaches the phase boundary from $t \le T$ via the
  left derivative $\Delta S = -\partial_T^- \Psi(T, H_c(T))$
  (`hasDerivWithinAt_psiSol_Iic_criticalField`). Whenever $\Delta S < 0$, $t \mapsto
  \Psi(t, H_c(T))$ is not two-sided differentiable at $T$.
* Well-definedness and finiteness of the strip integrals over $I_1$ and $I_2$ require the
  sub-Debye Zeeman condition $\mu_B H_c(T) < \hbar \omega_D$ (depicted in Figure 1 of Section 3,
  where $I_\uparrow$ and $I_\downarrow$ overlap around $\mu$, and implied on the box by
  $1.24\,T_0 < \hbar \omega_D$) so that $\xi + a H_c(T) + b H_c(T)^2 \ne 0$ throughout $I_1$ and
  $I_2$. Moreover, strict negativity $\Delta S < 0$ requires $T < \tau_1$ (as noted in the Remark
  on lines 742–744, since $\Delta S = 0$ at $T = \tau_1$) and strict monotonicity of $D$ on the
  active energy interval (contrasted with constant $D$ on line 710).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2501_12609

/-! ### 1. Grand potential along the gap solution and entropy gap definitions -/

/-- Superconducting-state grand potential $\Omega_S(T, H)$ evaluated at the BCS-Bogoliubov gap
solution $\Delta(T, H)$. -/
def superGrandPotentialSol (p : GrandPotentialParams) (T H : ℝ) : ℝ :=
  superGrandPotential p T H (fun _ ↦ gapSol p.toGapParams T H)

/-- Definitional unfolding of `superGrandPotentialSol`. -/
theorem superGrandPotentialSol_def (p : GrandPotentialParams) (T H : ℝ) :
    superGrandPotentialSol p T H =
      superGrandPotential p T H (fun _ ↦ gapSol p.toGapParams T H) := (rfl)

/-- Grand potential difference $\Psi(T, H) = \Omega_S(T, H) - \Omega_N(T, H)$ evaluated at the
BCS-Bogoliubov gap solution $\Delta(T, H)$. -/
def psiSol (p : GrandPotentialParams) (T H : ℝ) : ℝ :=
  grandPotentialDiff p T H (fun _ ↦ gapSol p.toGapParams T H)

/-- Definitional unfolding of `psiSol`. -/
theorem psiSol_def (p : GrandPotentialParams) (T H : ℝ) :
    psiSol p T H = grandPotentialDiff p T H (fun _ ↦ gapSol p.toGapParams T H) := (rfl)

/-- Difference of weighted singular-kernel integrals over the boundary strips $I_1$ and $I_2$:
$\int_{I_1} \frac{D(\xi+\mu)}{|\xi + aH + bH^2|}\,d\xi -
 \int_{I_2} \frac{D(\xi+\mu)}{|\xi + aH + bH^2|}\,d\xi$. -/
def stripIntegralDiff (p : GrandPotentialParams) (H : ℝ) : ℝ :=
  (∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
    p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ|) -
  (∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
    p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ|)

/-- Definitional unfolding of `stripIntegralDiff`. -/
theorem stripIntegralDiff_def (p : GrandPotentialParams) (H : ℝ) :
    stripIntegralDiff p H =
      (∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
        p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ|) -
      (∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
        p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ|) := (rfl)

/-- Explicit closed-form expression for the entropy gap at $(T, H_c(T))$:
$-\frac{1}{4}\,\frac{\partial f}{\partial T}(T, H_c(T)) \cdot \mathrm{stripIntegralDiff}(H_c(T))$.
-/
def entropyGapFormula (p : GrandPotentialParams) (T : ℝ) : ℝ :=
  -(1 / 4) * partialTSquaredGap p.toGapParams T (criticalField p.toGapParams T) *
    stripIntegralDiff p (criticalField p.toGapParams T)

/-- Definitional unfolding of `entropyGapFormula`. -/
theorem entropyGapFormula_def (p : GrandPotentialParams) (T : ℝ) :
    entropyGapFormula p T =
      -(1 / 4) * partialTSquaredGap p.toGapParams T (criticalField p.toGapParams T) *
        stripIntegralDiff p (criticalField p.toGapParams T) := (rfl)

/-- Entropy gap $\Delta S = S_S - S_N = -\partial_T^- \Psi(T, H_c(T))$ across the critical-field
phase boundary $(T, H_c(T))$, defined via the left temperature derivative of $\Psi(\cdot, H_c(T))$
approaching from the superconducting side $t \le T$. -/
def entropyGap (p : GrandPotentialParams) (T : ℝ) : ℝ :=
  -derivWithin (fun t ↦ psiSol p t (criticalField p.toGapParams T)) (Set.Iic T) T

/-- Definitional unfolding of `entropyGap`. -/
theorem entropyGap_def (p : GrandPotentialParams) (T : ℝ) :
    entropyGap p T =
      -derivWithin (fun t ↦ psiSol p t (criticalField p.toGapParams T)) (Set.Iic T) T := (rfl)

/-! ### 2. Boundary vanishing and continuity of $\Omega_N$, $\Omega_S$, and $\Psi$ on the box -/

private lemma psiSol_eq_zero_of_gapSol_eq_zero (p : GrandPotentialParams) {T H : ℝ}
    (h0 : gapSol p.toGapParams T H = 0) : psiSol p T H = 0 := by
  rw [psiSol_def, h0, grandPotentialDiff_zero]

private lemma psiSol_eq_zero_of_gapFun_nonpos {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) {T H : ℝ} (hF0 : gapFun p.toGapParams T H 0 ≤ 0) :
    psiSol p T H = 0 := by
  apply psiSol_eq_zero_of_gapSol_eq_zero
  rw [gapSol_def, squaredGap_eq_zero_of_gapFun_nonpos hp hF0, Real.sqrt_zero]

/-- Vanishing of the grand potential difference $\Psi(T, H_c(T)) = 0$ along the critical-field
curve. -/
theorem psiSol_at_criticalField {p : GrandPotentialParams} (hp : p.toGapParams.IsPositive)
    {T : ℝ} (hT : 0 < T) (hT_le : T ≤ criticalTemp p.toGapParams)
    (hbound : gapFun p.toGapParams T (1.245 * T / p.muB) 0 ≤ 0) :
    psiSol p T (criticalField p.toGapParams T) = 0 :=
  psiSol_eq_zero_of_gapSol_eq_zero p (gapSol_at_criticalField hp hT hT_le hbound)

/-- Vanishing of $\Psi(T, H) = 0$ throughout the normal-phase region $H_c(T) \le H \le
1.24\,T_0 / \mu_B$ of the parameter box. -/
theorem psiSol_eq_zero_of_criticalField_le {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) {T₀ T H : ℝ} (hT₀ : 0 < T₀)
    (hbound : gapFun p.toGapParams T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT : T ∈ Set.Icc T₀ (criticalTemp p.toGapParams))
    (hHc : criticalField p.toGapParams T ≤ H) (hHm : H ≤ 1.24 * T₀ / p.muB) :
    psiSol p T H = 0 :=
  psiSol_eq_zero_of_gapSol_eq_zero p
    (gapSol_eq_zero_of_criticalField_le hp hT₀ hbound hT hHc hHm)

private def sqDivHypot (q : ℝ × ℝ) : ℝ := q.1 ^ 2 / √(q.1 ^ 2 + q.2 ^ 2)

private lemma sqDivHypot_le_sqrt (q : ℝ × ℝ) : sqDivHypot q ≤ √(q.1 ^ 2 + q.2 ^ 2) := by
  dsimp [sqDivHypot]
  by_cases h : √(q.1 ^ 2 + q.2 ^ 2) = 0
  · simp [h]
  · have hpos : 0 < √(q.1 ^ 2 + q.2 ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [div_le_iff₀ hpos, Real.mul_self_sqrt (add_nonneg (sq_nonneg q.1) (sq_nonneg q.2))]
    exact le_add_of_nonneg_right (sq_nonneg q.2)

private lemma continuous_sqDivHypot : Continuous sqDivHypot := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h0 : q = (0, 0)
  · rw [h0, ContinuousAt]
    have hz : sqDivHypot (0, 0) = 0 := by simp [sqDivHypot]
    rw [hz]
    have hc : Continuous (fun x : ℝ × ℝ ↦ √(x.1 ^ 2 + x.2 ^ 2)) := by fun_prop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hc.tendsto (0, 0))
      (fun x ↦ div_nonneg (sq_nonneg x.1) (Real.sqrt_nonneg _)) sqDivHypot_le_sqrt
  · have hsum_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
      by_contra! hle
      have h1 : q.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      have h2 : q.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      exact h0 (Prod.ext h1 h2)
    change ContinuousAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 / √(x.1 ^ 2 + x.2 ^ 2)) q
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (Real.sqrt_pos.mpr hsum_pos).ne'

private lemma continuous_shiftXi_quad (p : GapParams) :
    Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ shiftXi p z.1.2.1 z.2) := by
  have heq : (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ shiftXi p z.1.2.1 z.2) =
      fun z ↦ z.2 + p.a * z.1.2.1 + p.b * z.1.2.1 ^ 2 := by ext z; rw [shiftXi_def]
  rw [heq]; fun_prop

private lemma continuous_quasiEnergy_quad (p : GapParams) :
    Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ quasiEnergy p z.1.2.1 z.1.2.2 z.2) := by
  have hs := continuous_shiftXi_quad p
  have heq : (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ quasiEnergy p z.1.2.1 z.1.2.2 z.2) =
      fun z ↦ √((shiftXi p z.1.2.1 z.2) ^ 2 + z.1.2.2 ^ 2) := by ext z; rw [quasiEnergy_def]
  rw [heq]; fun_prop

private lemma continuousOn_upIntegrand_const {p : GrandPotentialParams}
    (hdos : Continuous p.dos) :
    ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ upIntegrand p z.1.1 z.1.2.1 (fun _ ↦ z.1.2.2) z.2)
      ({q : ℝ × ℝ × ℝ | 0 < q.1} ×ˢ Set.univ) := by
  let W : Set ((ℝ × ℝ × ℝ) × ℝ) := {q : ℝ × ℝ × ℝ | 0 < q.1} ×ˢ Set.univ
  have hs := continuous_shiftXi_quad p.toGapParams
  have hE := continuous_quasiEnergy_quad p.toGapParams
  have h1 : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      sqDivHypot (shiftXi p.toGapParams z.1.2.1 z.2, z.1.2.2)) :=
    continuous_sqDivHypot.comp (hs.prodMk (by fun_prop))
  have h2 := continuous_sqDivHypot.comp
    ((by fun_prop : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.2.2).prodMk hs)
  have hβ : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ 1 / z.1.1) W :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun z hz ↦ hz.1.ne'
  have harg : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      quasiEnergy p.toGapParams z.1.2.1 z.1.2.2 z.2 + p.muB * z.1.2.1) W :=
    hE.continuousOn.add (by fun_prop)
  have hexp_pos : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      1 / (1 + Real.exp ((1 / z.1.1) *
        (quasiEnergy p.toGapParams z.1.2.1 z.1.2.2 z.2 + p.muB * z.1.2.1)))) W :=
    ContinuousOn.div continuousOn_const
      (continuousOn_const.add (Real.continuous_exp.comp_continuousOn (hβ.mul harg)))
      fun _ _ ↦ by positivity
  have hlog : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      2 * z.1.1 * Real.log (1 + Real.exp (-(1 / z.1.1) *
        (quasiEnergy p.toGapParams z.1.2.1 z.1.2.2 z.2 + p.muB * z.1.2.1)))) W :=
    (by fun_prop : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ 2 * z.1.1) W).mul
      (ContinuousOn.log (continuousOn_const.add
        (Real.continuous_exp.comp_continuousOn (hβ.neg.mul harg))) fun _ _ ↦ by positivity)
  have hdos_c : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ p.dos (z.2 + p.mu)) :=
    hdos.comp (by fun_prop)
  refine (hdos_c.continuousOn.mul
      (((hs.continuousOn.sub h1.continuousOn).sub (h2.continuousOn.mul hexp_pos)).sub hlog)).congr
    fun z _ ↦ ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, upIntegrand_def, quasiEnergy_def,
    sqDivHypot]
  rw [add_comm (z.1.2.2 ^ 2)]

private lemma continuousOn_downIntegrand_const {p : GrandPotentialParams}
    (hdos : Continuous p.dos) :
    ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ downIntegrand p z.1.1 z.1.2.1 (fun _ ↦ z.1.2.2) z.2)
      ({q : ℝ × ℝ × ℝ | 0 < q.1} ×ˢ Set.univ) := by
  let W : Set ((ℝ × ℝ × ℝ) × ℝ) := {q : ℝ × ℝ × ℝ | 0 < q.1} ×ˢ Set.univ
  have hs := continuous_shiftXi_quad p.toGapParams
  have hE := continuous_quasiEnergy_quad p.toGapParams
  have h1 : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      sqDivHypot (shiftXi p.toGapParams z.1.2.1 z.2, z.1.2.2)) :=
    continuous_sqDivHypot.comp (hs.prodMk (by fun_prop))
  have h2 := continuous_sqDivHypot.comp
    ((by fun_prop : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.2.2).prodMk hs)
  have hβ : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ 1 / z.1.1) W :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun z hz ↦ hz.1.ne'
  have harg : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      quasiEnergy p.toGapParams z.1.2.1 z.1.2.2 z.2 - p.muB * z.1.2.1) W :=
    hE.continuousOn.sub (by fun_prop)
  have hexp_neg : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      1 / (1 + Real.exp (-(1 / z.1.1) *
        (quasiEnergy p.toGapParams z.1.2.1 z.1.2.2 z.2 - p.muB * z.1.2.1)))) W :=
    ContinuousOn.div continuousOn_const
      (continuousOn_const.add (Real.continuous_exp.comp_continuousOn (hβ.neg.mul harg)))
      fun _ _ ↦ by positivity
  have hlog : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
      2 * z.1.1 * Real.log (1 + Real.exp (-(1 / z.1.1) *
        (quasiEnergy p.toGapParams z.1.2.1 z.1.2.2 z.2 - p.muB * z.1.2.1)))) W :=
    (by fun_prop : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ 2 * z.1.1) W).mul
      (ContinuousOn.log (continuousOn_const.add
        (Real.continuous_exp.comp_continuousOn (hβ.neg.mul harg))) fun _ _ ↦ by positivity)
  have hdos_c : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ p.dos (z.2 + p.mu)) :=
    hdos.comp (by fun_prop)
  refine (hdos_c.continuousOn.mul
      (((hs.continuousOn.sub (h1.continuousOn.add (h2.continuousOn.const_smul (2 : ℝ)))).add
        (h2.continuousOn.mul hexp_neg)).sub hlog)).congr
    fun z _ ↦ ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, downIntegrand_def, quasiEnergy_def, sqDivHypot]
  rw [add_comm (z.1.2.2 ^ 2), add_div, mul_div_assoc]

private lemma intervalIntegral_unit_eq_comap (ψ : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, ψ t) =
      ∫ y : Set.Icc (0 : ℝ) 1, ψ y.1 ∂(Measure.comap Subtype.val volume) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
      (Measure.comap Subtype.val volume) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [hemb.map_comap, Subtype.range_coe]
  rw [← hmap, hemb.integral_map]

private lemma isFiniteMeasure_comap_Icc :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  refine ⟨?_⟩
  rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top

private lemma integrable_continuous_comap_Icc {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Continuous g) :
    Integrable g (Measure.comap Subtype.val volume) := by
  let _ : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
    isFiniteMeasure_comap_Icc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ hC y (mem_univ y))

private lemma continuousOn_param_intervalIntegral {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU : IsOpen U) {F : E × ℝ → ℝ}
    (hF : ContinuousOn F (U ×ˢ Set.univ)) (a b : ℝ) :
    ContinuousOn (fun x : E ↦ ∫ ξ in a..b, F (x, ξ)) U := by
  by_cases hab : b - a = 0
  · simp [show a = b by linarith, continuousOn_const]
  · let ι : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ (b - a) * y.1 + a
    have hg : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))
        (Measure.comap Subtype.val volume) :=
      integrable_continuous_comap_Icc continuous_const
    have hunit : ContinuousOn
        (fun x : E ↦ ∫ y : Set.Icc (0 : ℝ) 1, (1 : ℝ) • F (x, ι y)
          ∂(Measure.comap Subtype.val volume)) U := fun x hx ↦
      (TauCeti.continuousAt_integral_smul_of_continuousOn hg (by fun_prop)
        (hU.prod isOpen_univ) hF fun _ ↦ ⟨hx, trivial⟩).continuousWithinAt
    refine (hunit.const_smul (b - a)).congr fun x _ ↦ ?_
    change (∫ ξ in a..b, F (x, ξ)) = (b - a) • _
    simp only [one_smul]
    rw [← intervalIntegral_unit_eq_comap (fun t ↦ F (x, (b - a) * t + a)),
      intervalIntegral.integral_comp_mul_add (fun ξ ↦ F (x, ξ)) hab]
    simp [smul_eq_mul, mul_inv_cancel_left₀ hab]

private lemma continuousOn_grandPotential_const {p : GrandPotentialParams}
    (hdos : Continuous p.dos) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ grandPotential p q.1 q.2.1 (fun _ ↦ q.2.2))
      {q : ℝ × ℝ × ℝ | 0 < q.1} := by
  let U : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  let φ₁ : (ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × ℝ := fun z ↦
    (z.1, z.2 - p.mu - p.a * z.1.2.1 - p.b * z.1.2.1 ^ 2 - p.muB * z.1.2.1)
  let φ₂ : (ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × ℝ := fun z ↦
    (z.1, z.2 - p.mu - p.a * z.1.2.1 - p.b * z.1.2.1 ^ 2 + p.muB * z.1.2.1)
  have hupF : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        upIntegrand p z.1.1 z.1.2.1 (fun _ ↦ z.1.2.2)
          (z.2 - p.mu - p.a * z.1.2.1 - p.b * z.1.2.1 ^ 2 - p.muB * z.1.2.1))
      (U ×ˢ Set.univ) :=
    (continuousOn_upIntegrand_const hdos).comp (by fun_prop : Continuous φ₁).continuousOn
      fun _ hz ↦ ⟨hz.1, trivial⟩
  have hdownF : ContinuousOn
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        downIntegrand p z.1.1 z.1.2.1 (fun _ ↦ z.1.2.2)
          (z.2 - p.mu - p.a * z.1.2.1 - p.b * z.1.2.1 ^ 2 + p.muB * z.1.2.1))
      (U ×ˢ Set.univ) :=
    (continuousOn_downIntegrand_const hdos).comp (by fun_prop : Continuous φ₂).continuousOn
      fun _ hz ↦ ⟨hz.1, trivial⟩
  set a := p.mu - p.hbar * p.omegaD
  set b := p.mu + p.hbar * p.omegaD
  have h1 := (continuousOn_param_intervalIntegral hU hupF a b).const_smul (1 / 2 : ℝ)
  have h2 := (continuousOn_param_intervalIntegral hU hdownF a b).const_smul (1 / 2 : ℝ)
  refine (h1.add h2).congr fun q _ ↦ ?_
  rw [← grandPotentialEnergyForm_eq_grandPotential, grandPotentialEnergyForm_def]
  simp [smul_eq_mul, a, b]

/-- Continuity of the normal-state grand potential $\Omega_N(T, H)$ on the parameter box
`gapFieldBox p.toGapParams T₀`. -/
theorem continuousOn_normalGrandPotential_box {p : GrandPotentialParams} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hdos : Continuous p.dos) :
    ContinuousOn (fun q : ℝ × ℝ ↦ normalGrandPotential p q.1 q.2)
      (gapFieldBox p.toGapParams T₀) := by
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ)))
      (gapFieldBox p.toGapParams T₀) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const)
  refine ((continuousOn_grandPotential_const hdos).comp hmap
      fun q hq ↦ lt_of_lt_of_le hT₀ (mem_gapFieldBox.mp hq).1.1).congr fun q _ ↦ ?_
  rw [normalGrandPotential_def]; rfl

/-- Continuity of the superconducting-state grand potential $\Omega_S(T, H)$ evaluated along the
gap solution on `gapFieldBox p.toGapParams T₀`. -/
theorem continuousOn_superGrandPotentialSol_box {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) {T₀ : ℝ} (hT₀ : 0 < T₀) (hdos : Continuous p.dos) :
    ContinuousOn (fun q : ℝ × ℝ ↦ superGrandPotentialSol p q.1 q.2)
      (gapFieldBox p.toGapParams T₀) := by
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, gapSol p.toGapParams q.1 q.2))
      (gapFieldBox p.toGapParams T₀) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk (continuousOn_gapSol_box hp hT₀))
  refine ((continuousOn_grandPotential_const hdos).comp hmap
      fun q hq ↦ lt_of_lt_of_le hT₀ (mem_gapFieldBox.mp hq).1.1).congr fun q _ ↦ ?_
  rw [superGrandPotentialSol_def, superGrandPotential_def]; rfl

/-- Continuity of the grand potential difference $\Psi(T, H)$ along the gap solution on
`gapFieldBox p.toGapParams T₀`. -/
theorem continuousOn_psiSol_box {p : GrandPotentialParams} (hp : p.toGapParams.IsPositive)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hdos : Continuous p.dos) :
    ContinuousOn (fun q : ℝ × ℝ ↦ psiSol p q.1 q.2) (gapFieldBox p.toGapParams T₀) := by
  refine ((continuousOn_superGrandPotentialSol_box hp hT₀ hdos).sub
      (continuousOn_normalGrandPotential_box hT₀ hdos)).congr fun q _ ↦ ?_
  simp only [Pi.sub_apply, psiSol_def, grandPotentialDiff_def, superGrandPotentialSol_def]

/-! ### 3. Boundary-strip integral identities and sign analysis -/

private lemma shiftXi_neg_on_stripLeft {p : GapParams} {H : ℝ} (hH : 0 ≤ H)
    (hmuB : 0 < p.muB) (hdebye : p.muB * H < p.hbar * p.omegaD) {ξ : ℝ}
    (hξ : ξ ∈ Set.uIcc (stripLeftLower p H) (stripLeftUpper p H)) :
    shiftXi p H ξ < 0 := by
  have hle : stripLeftLower p H ≤ stripLeftUpper p H := by
    rw [stripLeftLower_def, stripLeftUpper_def]; linarith [mul_nonneg hmuB.le hH]
  rw [Set.uIcc_of_le hle] at hξ
  have hup := hξ.2; rw [stripLeftUpper_def] at hup; rw [shiftXi_def]; linarith

private lemma shiftXi_pos_on_stripRight {p : GapParams} {H : ℝ} (hH : 0 ≤ H)
    (hmuB : 0 < p.muB) (hdebye : p.muB * H < p.hbar * p.omegaD) {ξ : ℝ}
    (hξ : ξ ∈ Set.uIcc (stripRightLower p H) (stripRightUpper p H)) :
    0 < shiftXi p H ξ := by
  have hle : stripRightLower p H ≤ stripRightUpper p H := by
    rw [stripRightLower_def, stripRightUpper_def]; linarith [mul_nonneg hmuB.le hH]
  rw [Set.uIcc_of_le hle] at hξ
  have hlow := hξ.1; rw [stripRightLower_def] at hlow; rw [shiftXi_def]; linarith

private lemma right_strip_eq_reflected_left_strip (p : GrandPotentialParams) (H : ℝ) :
    (∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
      p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ|) =
    ∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
      p.dos (-2 * (p.a * H + p.b * H ^ 2) - ξ + p.mu) / |shiftXi p.toGapParams H ξ| := by
  set d := -2 * (p.a * H + p.b * H ^ 2)
  have h1 : d - stripLeftUpper p.toGapParams H = stripRightLower p.toGapParams H := by
    rw [stripLeftUpper_def, stripRightLower_def]; dsimp [d]; ring
  have h2 : d - stripLeftLower p.toGapParams H = stripRightUpper p.toGapParams H := by
    rw [stripLeftLower_def, stripRightUpper_def]; dsimp [d]; ring
  rw [← h1, ← h2,
    ← intervalIntegral.integral_comp_sub_left
      (fun η ↦ p.dos (η + p.mu) / |shiftXi p.toGapParams H η|) d]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hs : shiftXi p.toGapParams H (d - ξ) = -shiftXi p.toGapParams H ξ := by
    rw [shiftXi_def, shiftXi_def]; dsimp [d]; ring
  rw [hs, abs_neg]

/-- At zero external magnetic field $H = 0$, the boundary-strip integral difference vanishes. -/
@[simp]
theorem stripIntegralDiff_zero (p : GrandPotentialParams) : stripIntegralDiff p 0 = 0 := by
  rw [stripIntegralDiff_def]
  have hL : stripLeftLower p.toGapParams 0 = stripLeftUpper p.toGapParams 0 := by
    rw [stripLeftLower_def, stripLeftUpper_def]; ring
  have hR : stripRightLower p.toGapParams 0 = stripRightUpper p.toGapParams 0 := by
    rw [stripRightLower_def, stripRightUpper_def]; ring
  rw [hL, hR, intervalIntegral.integral_same, intervalIntegral.integral_same, sub_self]

/-- For a constant density of states, `stripIntegralDiff p H = 0` for all $H$. -/
theorem stripIntegralDiff_const_dos (p : GrandPotentialParams) {c : ℝ}
    (hdos : ∀ x, p.dos x = c) (H : ℝ) : stripIntegralDiff p H = 0 := by
  rw [stripIntegralDiff_def, right_strip_eq_reflected_left_strip]
  simp_rw [hdos]
  exact sub_self _

/-- Single-strip representation of `stripIntegralDiff` over the left strip $I_1$ by reflection
$\xi \mapsto -2(aH + bH^2) - \xi$. -/
theorem stripIntegralDiff_eq_left_integral {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) {H : ℝ} (hH : 0 ≤ H)
    (hdebye : p.muB * H < p.hbar * p.omegaD) (hdos : Continuous p.dos) :
    stripIntegralDiff p H =
      ∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
        (p.dos (ξ + p.mu) - p.dos (-2 * (p.a * H + p.b * H ^ 2) - ξ + p.mu)) /
          |shiftXi p.toGapParams H ξ| := by
  rw [stripIntegralDiff_def, right_strip_eq_reflected_left_strip]
  set a := stripLeftLower p.toGapParams H
  set b := stripLeftUpper p.toGapParams H
  have hne : ∀ ξ ∈ Set.uIcc a b, |shiftXi p.toGapParams H ξ| ≠ 0 := fun ξ hξ ↦
    abs_ne_zero.mpr (shiftXi_neg_on_stripLeft hH hp.muB_pos hdebye hξ).ne
  have hsh : Continuous (fun ξ ↦ |shiftXi p.toGapParams H ξ|) := by
    have heq : shiftXi p.toGapParams H = fun ξ ↦ ξ + p.a * H + p.b * H ^ 2 := by
      ext ξ; rw [shiftXi_def]
    exact continuous_abs.comp (by rw [heq]; fun_prop)
  have hint1 : IntervalIntegrable
      (fun ξ ↦ p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ|) volume a b :=
    (ContinuousOn.div (hdos.comp (by fun_prop)).continuousOn hsh.continuousOn hne)
      |>.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun ξ ↦ p.dos (-2 * (p.a * H + p.b * H ^ 2) - ξ + p.mu) / |shiftXi p.toGapParams H ξ|)
      volume a b :=
    (ContinuousOn.div (hdos.comp (by fun_prop)).continuousOn hsh.continuousOn hne)
      |>.intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_congr fun ξ _ ↦ (sub_div _ _ _).symm

/-- Strict negativity of `stripIntegralDiff p H` for $0 < H$ with $\mu_B H < \hbar \omega_D$
whenever the density of states `p.dos` is continuous and strictly increasing on the active energy
interval $[\text{stripLeftLower}(H) + \mu, \text{stripRightUpper}(H) + \mu]$. -/
theorem stripIntegralDiff_neg {p : GrandPotentialParams} (hp : p.toGapParams.IsPositive)
    {H : ℝ} (hH : 0 < H) (hdebye : p.muB * H < p.hbar * p.omegaD)
    (hdos_cont : Continuous p.dos)
    (hdos_mono : StrictMonoOn p.dos
      (Set.Icc (stripLeftLower p.toGapParams H + p.mu)
        (stripRightUpper p.toGapParams H + p.mu))) :
    stripIntegralDiff p H < 0 := by
  rw [stripIntegralDiff_eq_left_integral hp hH.le hdebye hdos_cont]
  set a := stripLeftLower p.toGapParams H
  set b := stripLeftUpper p.toGapParams H
  have hab : a < b := stripLeftLower_lt_stripLeftUpper hp hH
  let g : ℝ → ℝ := fun ξ ↦
    (p.dos (ξ + p.mu) - p.dos (-2 * (p.a * H + p.b * H ^ 2) - ξ + p.mu)) /
      |shiftXi p.toGapParams H ξ|
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have hsh : Continuous (fun ξ ↦ |shiftXi p.toGapParams H ξ|) := by
      have heq : shiftXi p.toGapParams H = fun ξ ↦ ξ + p.a * H + p.b * H ^ 2 := by
        ext ξ; rw [shiftXi_def]
      exact continuous_abs.comp (by rw [heq]; fun_prop)
    refine ContinuousOn.div
      ((hdos_cont.comp (by fun_prop)).sub (hdos_cont.comp (by fun_prop))).continuousOn
      hsh.continuousOn fun ξ hξ ↦ ?_
    rw [← Set.uIcc_of_le hab.le] at hξ
    exact abs_ne_zero.mpr (shiftXi_neg_on_stripLeft hH.le hp.muB_pos hdebye hξ).ne
  have hg_neg : ∀ ξ ∈ Set.Icc a b, g ξ < 0 := by
    intro ξ hξ
    have hξu : ξ ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab.le]
    have hs_neg := shiftXi_neg_on_stripLeft hH.le hp.muB_pos hdebye hξu
    have hb_lt_R : b < stripRightUpper p.toGapParams H := by
      dsimp [b]; rw [stripLeftUpper_def, stripRightUpper_def]; linarith [hp.debye_pos]
    have ha_lt_RL : a < stripRightLower p.toGapParams H := by
      dsimp [a]; rw [stripLeftLower_def, stripRightLower_def]; linarith [hp.debye_pos]
    have hrefl_low : stripRightLower p.toGapParams H ≤ -2 * (p.a * H + p.b * H ^ 2) - ξ := by
      have h2 := hξ.2; dsimp [b] at h2; rw [stripLeftUpper_def] at h2
      rw [stripRightLower_def]; linarith
    have hrefl_high : -2 * (p.a * H + p.b * H ^ 2) - ξ ≤ stripRightUpper p.toGapParams H := by
      have h1 := hξ.1; dsimp [a] at h1; rw [stripLeftLower_def] at h1
      rw [stripRightUpper_def]; linarith
    have hmem1 : ξ + p.mu ∈ Set.Icc (a + p.mu) (stripRightUpper p.toGapParams H + p.mu) :=
      ⟨by linarith [hξ.1], by linarith [hξ.2, hb_lt_R]⟩
    have hmem2 : -2 * (p.a * H + p.b * H ^ 2) - ξ + p.mu ∈
        Set.Icc (a + p.mu) (stripRightUpper p.toGapParams H + p.mu) :=
      ⟨by linarith [ha_lt_RL, hrefl_low], by linarith [hrefl_high]⟩
    have hlt_arg : ξ + p.mu < -2 * (p.a * H + p.b * H ^ 2) - ξ + p.mu := by
      rw [shiftXi_def] at hs_neg; linarith
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hdos_mono hmem1 hmem2 hlt_arg))
      (abs_pos.mpr hs_neg.ne)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hg_cont
  have hle : (∫ ξ in a..b, g ξ) ≤ ∫ _ in a..b, g ξ₀ :=
    intervalIntegral.integral_mono_on hab.le
      (hg_cont.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const hξ₀_max
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg (sub_pos.mpr hab) (hg_neg ξ₀ hξ₀_mem))

/-! ### 4. Smooth three-interval decomposition, left/right derivatives, and phase transition -/

private def awayStripDomain (p : GapParams) (H : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | 0 < z.1.1 ∧ 0 < (shiftXi p H z.2) ^ 2 + z.1.2}

private lemma contDiff_shiftXi_slice (p : GapParams) (H : ℝ) :
    ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ shiftXi p H z.2) := by
  have heq : (fun z : (ℝ × ℝ) × ℝ ↦ shiftXi p H z.2) =
      fun z ↦ z.2 + p.a * H + p.b * H ^ 2 := by ext z; rw [shiftXi_def]
  rw [heq]; fun_prop

private lemma isOpen_awayStripDomain (p : GapParams) (H : ℝ) :
    IsOpen (awayStripDomain p H) := by
  have hsh : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ (shiftXi p H z.2) ^ 2 + z.1.2) :=
    ((contDiff_shiftXi_slice p H).continuous.pow 2).add (by fun_prop)
  exact (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt continuous_const hsh)

private def upStripKernel (p : GrandPotentialParams) (H : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  let t := z.1.1; let Y := z.1.2; let s := shiftXi p.toGapParams H z.2; let E := √(s ^ 2 + Y)
  let β := 1 / t
  s - s ^ 2 / E - Y / E * (1 / (1 + Real.exp (β * (E + p.muB * H)))) -
    2 * t * Real.log (1 + Real.exp (-β * (E + p.muB * H)))

private def downStripKernel (p : GrandPotentialParams) (H : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  let t := z.1.1; let Y := z.1.2; let s := shiftXi p.toGapParams H z.2; let E := √(s ^ 2 + Y)
  let β := 1 / t
  s - (s ^ 2 + 2 * Y) / E + Y / E * (1 / (1 + Real.exp (-β * (E - p.muB * H)))) -
    2 * t * Real.log (1 + Real.exp (-β * (E - p.muB * H)))

private def overlapSmoothKernel (p : GrandPotentialParams) (H : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  let t := z.1.1; let Y := z.1.2; let s := shiftXi p.toGapParams H z.2
  let w := (s ^ 2 + Y) / t ^ 2
  2 * s - 2 * t * Real.log (2 * (coshSqrt w + Real.cosh (p.muB * H / t))) +
    Y * gapKernel p.toGapParams t H Y z.2

private lemma contDiffOn_upStripKernel (p : GrandPotentialParams) (H : ℝ) :
    ContDiffOn ℝ 1 (upStripKernel p H) (awayStripDomain p.toGapParams H) := by
  let W := awayStripDomain p.toGapParams H
  have hs := contDiff_shiftXi_slice p.toGapParams H
  have hE : ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ √((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2)) W :=
    ((hs.pow 2).add (by fun_prop)).contDiffOn.sqrt fun z hz ↦ hz.2.ne'
  have hE_ne : ∀ z ∈ W, √((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) ≠ 0 :=
    fun z hz ↦ (Real.sqrt_pos.mpr hz.2).ne'
  have hβ : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ 1 / z.1.1) W :=
    ContDiffOn.div contDiffOn_const (by fun_prop) fun z hz ↦ hz.1.ne'
  have harg := hE.add (contDiffOn_const (c := p.muB * H))
  have hexp1 : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦
      1 / (1 + Real.exp ((1 / z.1.1) *
        (√((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) + p.muB * H)))) W :=
    ContDiffOn.div contDiffOn_const
      (contDiffOn_const.add (Real.contDiff_exp.comp_contDiffOn (hβ.mul harg)))
      fun _ _ ↦ by positivity
  have hlog : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦
      2 * z.1.1 * Real.log (1 + Real.exp (-(1 / z.1.1) *
        (√((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) + p.muB * H)))) W :=
    (by fun_prop : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ 2 * z.1.1) W).mul
      (ContDiffOn.log (contDiffOn_const.add
        (Real.contDiff_exp.comp_contDiffOn (hβ.neg.mul harg))) fun _ _ ↦ by positivity)
  have hY : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) W := by fun_prop
  exact (((hs.contDiffOn.sub ((hs.pow 2).contDiffOn.div hE hE_ne)).sub
    ((hY.div hE hE_ne).mul hexp1)).sub hlog)

private lemma contDiffOn_downStripKernel (p : GrandPotentialParams) (H : ℝ) :
    ContDiffOn ℝ 1 (downStripKernel p H) (awayStripDomain p.toGapParams H) := by
  let W := awayStripDomain p.toGapParams H
  have hs := contDiff_shiftXi_slice p.toGapParams H
  have hE : ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ √((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2)) W :=
    ((hs.pow 2).add (by fun_prop)).contDiffOn.sqrt fun z hz ↦ hz.2.ne'
  have hE_ne : ∀ z ∈ W, √((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) ≠ 0 :=
    fun z hz ↦ (Real.sqrt_pos.mpr hz.2).ne'
  have hβ : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ 1 / z.1.1) W :=
    ContDiffOn.div contDiffOn_const (by fun_prop) fun z hz ↦ hz.1.ne'
  have harg := hE.sub (contDiffOn_const (c := p.muB * H))
  have hexp1 : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦
      1 / (1 + Real.exp (-(1 / z.1.1) *
        (√((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) - p.muB * H)))) W :=
    ContDiffOn.div contDiffOn_const
      (contDiffOn_const.add (Real.contDiff_exp.comp_contDiffOn (hβ.neg.mul harg)))
      fun _ _ ↦ by positivity
  have hlog : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦
      2 * z.1.1 * Real.log (1 + Real.exp (-(1 / z.1.1) *
        (√((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) - p.muB * H)))) W :=
    (by fun_prop : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ 2 * z.1.1) W).mul
      (ContDiffOn.log (contDiffOn_const.add
        (Real.contDiff_exp.comp_contDiffOn (hβ.neg.mul harg))) fun _ _ ↦ by positivity)
  have hY : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) W := by fun_prop
  have hnum2 : ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ (shiftXi p.toGapParams H z.2) ^ 2 + 2 * z.1.2) W :=
    (hs.pow 2).contDiffOn.add ((contDiffOn_const (c := (2 : ℝ))).mul hY)
  exact (((hs.contDiffOn.sub (hnum2.div hE hE_ne)).add
    ((hY.div hE hE_ne).mul hexp1)).sub hlog)

private def overlapDomain (H : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | (z.1.1, H, z.1.2) ∈ gapDomainOpen}

private lemma isOpen_overlapDomain (H : ℝ) : IsOpen (overlapDomain H) :=
  isOpen_gapDomainOpen.preimage (by fun_prop)

private lemma contDiffOn_overlapSmoothKernel (p : GrandPotentialParams) (H : ℝ) :
    ContDiffOn ℝ 1 (overlapSmoothKernel p H) (overlapDomain H) := by
  let W := overlapDomain H
  have hs := contDiff_shiftXi_slice p.toGapParams H
  have hw : ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ ((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) / z.1.1 ^ 2) W :=
    ContDiffOn.div (((hs.pow 2).add (by fun_prop)).contDiffOn) (by fun_prop)
      fun z hz ↦ (sq_pos_of_pos (mem_gapDomainOpen.mp hz).1).ne'
  have hz1 : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ p.muB * H / z.1.1) W :=
    ContDiffOn.div contDiffOn_const (by fun_prop) fun z hz ↦ (mem_gapDomainOpen.mp hz).1.ne'
  have hsum_pos : ∀ z ∈ W,
      0 < 2 * (coshSqrt (((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) / z.1.1 ^ 2) +
        Real.cosh (p.muB * H / z.1.1)) := by
    intro z hz
    have hq := mem_gapDomainOpen.mp hz
    have hgt : -(1 / 2 : ℝ) < ((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) / z.1.1 ^ 2 := by
      have hdiv := div_lt_div_of_pos_right
        (lt_of_lt_of_le (hq.2 : -(z.1.1 ^ 2) / 2 < z.1.2)
          (le_add_of_nonneg_left (sq_nonneg (shiftXi p.toGapParams H z.2))))
        (sq_pos_of_pos (hq.1 : 0 < z.1.1))
      have hlhs : -(z.1.1 ^ 2) / 2 / z.1.1 ^ 2 = -(1 / 2 : ℝ) := by field_simp [hq.1.ne']
      rwa [hlhs] at hdiv
    exact mul_pos two_pos (coshSqrt_add_pos (by linarith) (Real.cosh_pos _).le)
  have hinner : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦
      2 * (coshSqrt (((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) / z.1.1 ^ 2) +
        Real.cosh (p.muB * H / z.1.1))) W :=
    (contDiffOn_const (c := (2 : ℝ))).mul
      ((contDiff_coshSqrt.comp_contDiffOn hw).add (Real.contDiff_cosh.comp_contDiffOn hz1))
  have hlog : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦
      2 * z.1.1 * Real.log (2 * (coshSqrt
        (((shiftXi p.toGapParams H z.2) ^ 2 + z.1.2) / z.1.1 ^ 2) +
        Real.cosh (p.muB * H / z.1.1)))) W :=
    (by fun_prop : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ 2 * z.1.1) W).mul
      (ContDiffOn.log hinner fun z hz ↦ (hsum_pos z hz).ne')
  have hJ : ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ gapKernel p.toGapParams z.1.1 H z.1.2 z.2) W :=
    ((contDiffOn_gapKernel p.toGapParams).of_le (by simp)).comp
      (by fun_prop : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ ((z.1.1, H, z.1.2), z.2))).contDiffOn
      fun _ hz ↦ ⟨hz, trivial⟩
  exact (((contDiff_const (c := (2 : ℝ))).mul hs).contDiffOn.sub hlog).add
    ((by fun_prop : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) W).mul hJ)

private lemma upIntegrand_eq_stripKernel (p : GrandPotentialParams) {t H Y : ℝ} (hY : 0 ≤ Y)
    (ξ : ℝ) :
    upIntegrand p t H (fun _ ↦ √Y) ξ = p.dos (ξ + p.mu) * upStripKernel p H ((t, Y), ξ) := by
  rw [upIntegrand_def, quasiEnergy_def, Real.sq_sqrt hY]; rfl

private lemma downIntegrand_eq_stripKernel (p : GrandPotentialParams) {t H Y : ℝ} (hY : 0 ≤ Y)
    (ξ : ℝ) :
    downIntegrand p t H (fun _ ↦ √Y) ξ = p.dos (ξ + p.mu) * downStripKernel p H ((t, Y), ξ) := by
  rw [downIntegrand_def, quasiEnergy_def, Real.sq_sqrt hY]; rfl

private lemma upIntegrand_add_downIntegrand_eq (p : GrandPotentialParams) {t H Y : ℝ}
    (ht : 0 < t) (hY : 0 ≤ Y) (ξ : ℝ) :
    upIntegrand p t H (fun _ ↦ √Y) ξ + downIntegrand p t H (fun _ ↦ √Y) ξ =
      p.dos (ξ + p.mu) * overlapSmoothKernel p H ((t, Y), ξ) := by
  rw [upIntegrand_def, downIntegrand_def, quasiEnergy_def, Real.sq_sqrt hY, ← mul_add]
  congr 1
  dsimp only [overlapSmoothKernel]
  set s := shiftXi p.toGapParams H ξ
  set E := √(s ^ 2 + Y)
  set β := 1 / t
  by_cases hE0 : s = 0 ∧ Y = 0
  · rcases hE0 with ⟨hs0, hY0⟩
    have hE_zero : E = 0 := by simp [E, hs0, hY0]
    simp only [hs0, hY0, hE_zero, zero_pow two_ne_zero, zero_div, sub_zero, zero_mul, add_zero,
      zero_add, zero_sub, mul_zero, coshSqrt_zero]
    have hx2 : -β * -(p.muB * H) = p.muB * H / t := by dsimp [β]; ring
    have hx3 : -β * (p.muB * H) = -(p.muB * H / t) := by dsimp [β]; ring
    rw [hx2, hx3]
    have hprod : (1 + Real.exp (-(p.muB * H / t))) * (1 + Real.exp (p.muB * H / t)) =
        2 * (1 + Real.cosh (p.muB * H / t)) := by
      set x := p.muB * H / t
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp [(Real.exp_pos x).ne']; ring
    rw [← hprod, Real.log_mul (by positivity) (by positivity)]; ring
  · have hsY : shiftXi p.toGapParams H ξ ≠ 0 ∨ 0 < Y := by
      rcases hY.eq_or_lt with rfl | hYp
      · exact Or.inl fun hs0 ↦ hE0 ⟨hs0, rfl⟩
      · exact Or.inr hYp
    have hrad_pos : 0 < s ^ 2 + Y :=
      hsY.elim (fun hs ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) hY)
        (fun hYp ↦ add_pos_of_nonneg_of_pos (sq_nonneg s) hYp)
    have hE_pos : 0 < E := Real.sqrt_pos.mpr hrad_pos
    have hE_sq : E ^ 2 = s ^ 2 + Y := Real.sq_sqrt hrad_pos.le
    have hrat : s - s ^ 2 / E + (s - (s ^ 2 + 2 * Y) / E) = 2 * s - 2 * E := by
      field_simp [hE_pos.ne']; linarith [hE_sq]
    have hlog_id :
        -2 * E - 2 * t * Real.log (1 + Real.exp (-β * (E + p.muB * H))) -
          2 * t * Real.log (1 + Real.exp (-β * (E - p.muB * H))) =
        -2 * t * Real.log (2 * (coshSqrt ((s ^ 2 + Y) / t ^ 2) +
          Real.cosh (p.muB * H / t))) := by
      set u := E / t; set v := p.muB * H / t
      have hw_eq : (s ^ 2 + Y) / t ^ 2 = u ^ 2 := by dsimp [u]; rw [div_pow, hE_sq]
      have ha1 : -β * (E + p.muB * H) = -(u + v) := by dsimp [β, u, v]; ring
      have ha2 : -β * (E - p.muB * H) = -(u - v) := by dsimp [β, u, v]; ring
      have hEt : -2 * E = -2 * t * Real.log (Real.exp u) := by
        rw [Real.log_exp]; dsimp [u]; field_simp [ht.ne']
      rw [hw_eq, coshSqrt_sq, ha1, ha2, hEt]
      have hexp_prod :
          Real.exp u * (1 + Real.exp (-(u + v))) * (1 + Real.exp (-(u - v))) =
            2 * (Real.cosh u + Real.cosh v) := by
        have hp1 : Real.exp (-(u + v)) = (Real.exp u)⁻¹ * (Real.exp v)⁻¹ := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
        have hp2 : Real.exp (-(u - v)) = (Real.exp u)⁻¹ * Real.exp v := by
          rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg]; ring
        rw [hp1, hp2, Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos u).ne', (Real.exp_pos v).ne']; ring
      rw [← hexp_prod, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos u).ne' (by positivity)]; ring
    have hfd_id :
        -(Y / E * (1 / (1 + Real.exp (β * (E + p.muB * H))))) +
          Y / E * (1 / (1 + Real.exp (-β * (E - p.muB * H)))) =
        Y * gapKernel p.toGapParams t H Y ξ := by
      rw [gapKernel_eq_of_pos ht hY hsY]
      change -(Y / E * (1 / (1 + Real.exp (β * (E + p.muB * H))))) +
          Y / E * (1 / (1 + Real.exp (-β * (E - p.muB * H)))) =
        Y * ((1 / E) * Real.sinh (E / t) /
          (Real.cosh (E / t) + Real.cosh (p.muB * H / t)))
      have he1 : E / t = β * E := by dsimp [β]; ring
      have he2 : p.muB * H / t = β * p.muB * H := by dsimp [β]; ring
      rw [he1, he2, mul_div_assoc, sinh_div_cosh_add_cosh_eq β E p.muB H]
      set x := β * (E - p.muB * H)
      have hneg_exp : 1 / (1 + Real.exp (-x)) = 1 - 1 / (Real.exp x + 1) := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos x).ne', (by positivity : Real.exp x + 1 ≠ 0),
          (by positivity : 1 + (Real.exp x)⁻¹ ≠ 0)]; ring
      have hx_arg : -β * (E - p.muB * H) = -x := by dsimp [x]; ring
      rw [hx_arg, hneg_exp]; ring
    linarith

private lemma hasDerivAt_mul_self_zero {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 0) :
    HasDerivAt (fun y : ℝ ↦ y * φ y) (φ 0) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).mul hφ.hasDerivAt
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

private lemma hasDerivAt_sqrt_add_zero {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ √(s ^ 2 + y)) (1 / (2 * |s|)) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_add (s ^ 2)).sqrt
    (by rw [add_zero]; exact (sq_pos_of_ne_zero hs).ne')
  rwa [add_zero, Real.sqrt_sq_eq_abs] at hd

private lemma hasDerivAt_upStripKernel_Y_zero (p : GrandPotentialParams) {T H ξ : ℝ}
    (hT : 0 < T) (hs : shiftXi p.toGapParams H ξ ≠ 0) :
    HasDerivAt (fun y ↦ upStripKernel p H ((T, y), ξ))
      (1 / (2 * |shiftXi p.toGapParams H ξ|)) 0 := by
  set s := shiftXi p.toGapParams H ξ
  set a0 := |s|
  have ha0_pos : 0 < a0 := abs_pos.mpr hs
  have hE0 : √(s ^ 2 + (0 : ℝ)) = a0 := by rw [add_zero, Real.sqrt_sq_eq_abs]
  have hE_deriv : HasDerivAt (fun y : ℝ ↦ √(s ^ 2 + y)) (1 / (2 * a0)) 0 :=
    hasDerivAt_sqrt_add_zero hs
  set β := 1 / T
  have h1 : HasDerivAt (fun y : ℝ ↦ s - s ^ 2 / √(s ^ 2 + y)) (1 / (2 * a0)) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) s).sub
      ((hasDerivAt_const (0 : ℝ) (s ^ 2)).div hE_deriv (by rw [hE0]; exact ha0_pos.ne'))
    refine hd.congr_deriv ?_
    rw [hE0, (sq_abs s).symm]; field_simp [ha0_pos.ne']; ring
  let φ : ℝ → ℝ := fun y ↦
    1 / √(s ^ 2 + y) * (1 / (1 + Real.exp (β * (√(s ^ 2 + y) + p.muB * H))))
  have hφ_diff : DifferentiableAt ℝ φ 0 := by
    have hEd := hE_deriv.differentiableAt
    dsimp [φ]
    exact (differentiableAt_const (1 : ℝ) |>.div hEd (by rw [hE0]; exact ha0_pos.ne')).mul
      (differentiableAt_const (1 : ℝ) |>.div
        ((differentiableAt_const (1 : ℝ)).add (((hEd.add_const (p.muB * H)).const_mul β).exp))
        (by positivity))
  have h2 : HasDerivAt (fun y : ℝ ↦ y / √(s ^ 2 + y) *
      (1 / (1 + Real.exp (β * (√(s ^ 2 + y) + p.muB * H))))) (φ 0) 0 :=
    (hasDerivAt_mul_self_zero hφ_diff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp [φ]; ring)
  have h3 : HasDerivAt (fun y : ℝ ↦
      2 * T * Real.log (1 + Real.exp (-β * (√(s ^ 2 + y) + p.muB * H)))) (-φ 0) 0 := by
    have hu := (hE_deriv.add_const (p.muB * H)).const_mul (-β)
    have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-β * (√(s ^ 2 + y) + p.muB * H)))
        (Real.exp (-β * (a0 + p.muB * H)) * (-β * (1 / (2 * a0)))) 0 := by
      have h := hu.exp.const_add (1 : ℝ); rwa [hE0] at h
    refine ((hexp.log (by positivity)).const_mul (2 * T)).congr_deriv ?_
    dsimp [φ, β]; rw [hE0]
    set x := 1 / T * (a0 + p.muB * H)
    have hnx : -(1 / T) * (a0 + p.muB * H) = -x := by dsimp [x]; ring
    rw [hnx, Real.exp_neg]
    field_simp [hT.ne', ha0_pos.ne', (Real.exp_pos x).ne',
      (by positivity : 1 + Real.exp x ≠ 0), (by positivity : 1 + (Real.exp x)⁻¹ ≠ 0)]; ring
  exact (((h1.sub h2).sub h3).congr_deriv (by ring))

private lemma hasDerivAt_downStripKernel_Y_zero (p : GrandPotentialParams) {T H ξ : ℝ}
    (hT : 0 < T) (hs : shiftXi p.toGapParams H ξ ≠ 0) :
    HasDerivAt (fun y ↦ downStripKernel p H ((T, y), ξ))
      (-(1 / (2 * |shiftXi p.toGapParams H ξ|))) 0 := by
  set s := shiftXi p.toGapParams H ξ
  set a0 := |s|
  have ha0_pos : 0 < a0 := abs_pos.mpr hs
  have hE0 : √(s ^ 2 + (0 : ℝ)) = a0 := by rw [add_zero, Real.sqrt_sq_eq_abs]
  have hE_deriv : HasDerivAt (fun y : ℝ ↦ √(s ^ 2 + y)) (1 / (2 * a0)) 0 :=
    hasDerivAt_sqrt_add_zero hs
  set β := 1 / T
  have h1 : HasDerivAt (fun y : ℝ ↦ s - (s ^ 2 + 2 * y) / √(s ^ 2 + y)) (-3 / (2 * a0)) 0 := by
    have hnum : HasDerivAt (fun y : ℝ ↦ s ^ 2 + 2 * y) 2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).const_add (s ^ 2)
    have hd := (hasDerivAt_const (0 : ℝ) s).sub
      (hnum.div hE_deriv (by rw [hE0]; exact ha0_pos.ne'))
    refine hd.congr_deriv ?_
    rw [hE0, (sq_abs s).symm]; field_simp [ha0_pos.ne']; ring
  let ψ : ℝ → ℝ := fun y ↦
    1 / √(s ^ 2 + y) * (1 / (1 + Real.exp (-β * (√(s ^ 2 + y) - p.muB * H))))
  have hψ_diff : DifferentiableAt ℝ ψ 0 := by
    have hEd := hE_deriv.differentiableAt
    dsimp [ψ]
    exact (differentiableAt_const (1 : ℝ) |>.div hEd (by rw [hE0]; exact ha0_pos.ne')).mul
      (differentiableAt_const (1 : ℝ) |>.div
        ((differentiableAt_const (1 : ℝ)).add (((hEd.sub_const (p.muB * H)).const_mul (-β)).exp))
        (by positivity))
  have h2 : HasDerivAt (fun y : ℝ ↦ y / √(s ^ 2 + y) *
      (1 / (1 + Real.exp (-β * (√(s ^ 2 + y) - p.muB * H))))) (ψ 0) 0 :=
    (hasDerivAt_mul_self_zero hψ_diff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp [ψ]; ring)
  have h3 : HasDerivAt (fun y : ℝ ↦
      2 * T * Real.log (1 + Real.exp (-β * (√(s ^ 2 + y) - p.muB * H)))) (ψ 0 - 1 / a0) 0 := by
    have hv := (hE_deriv.sub_const (p.muB * H)).const_mul (-β)
    have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-β * (√(s ^ 2 + y) - p.muB * H)))
        (Real.exp (-β * (a0 - p.muB * H)) * (-β * (1 / (2 * a0)))) 0 := by
      have h := hv.exp.const_add (1 : ℝ); rwa [hE0] at h
    refine ((hexp.log (by positivity)).const_mul (2 * T)).congr_deriv ?_
    dsimp [ψ, β]; rw [hE0]
    set v0 := -(1 / T) * (a0 - p.muB * H)
    field_simp [hT.ne', ha0_pos.ne', (by positivity : 1 + Real.exp v0 ≠ 0)]; ring
  refine ((h1.add h2).sub h3).congr_deriv ?_
  field_simp [ha0_pos.ne']; ring

private lemma hasDerivAt_overlapSmoothKernel_Y_zero (p : GrandPotentialParams) {T H : ℝ}
    (hT : 0 < T) (ξ : ℝ) :
    HasDerivAt (fun y ↦ overlapSmoothKernel p H ((T, y), ξ)) 0 0 := by
  set s := shiftXi p.toGapParams H ξ
  set w0 := (s ^ 2 + 0) / T ^ 2
  set c := Real.cosh (p.muB * H / T)
  have hw : HasDerivAt (fun y : ℝ ↦ (s ^ 2 + y) / T ^ 2) (1 / T ^ 2) 0 := by
    simpa [one_div] using ((hasDerivAt_id' (0 : ℝ)).const_add (s ^ 2)).div_const (T ^ 2)
  have hw0_nn : 0 ≤ w0 := by dsimp [w0]; positivity
  have hden_pos : 0 < coshSqrt w0 + c :=
    coshSqrt_add_pos (by linarith) (Real.cosh_pos _).le
  have hinner : HasDerivAt (fun y : ℝ ↦ 2 * (coshSqrt ((s ^ 2 + y) / T ^ 2) + c))
      (2 * (sinhDivSqrt w0 / 2 * (1 / T ^ 2))) 0 :=
    (((hasDerivAt_coshSqrt w0).comp 0 hw).add_const c).const_mul 2
  have hlog : HasDerivAt
      (fun y : ℝ ↦ 2 * T * Real.log (2 * (coshSqrt ((s ^ 2 + y) / T ^ 2) + c)))
      (gapKernel p.toGapParams T H 0 ξ) 0 := by
    refine ((hinner.log (mul_pos two_pos hden_pos).ne').const_mul (2 * T)).congr_deriv ?_
    rw [gapKernel_def]; dsimp [w0, c, s]; field_simp [hT.ne', hden_pos.ne']
  have hJ_diff : DifferentiableAt ℝ (fun y : ℝ ↦ gapKernel p.toGapParams T H y ξ) 0 := by
    have heq : (fun y : ℝ ↦ gapKernel p.toGapParams T H y ξ) = fun y ↦
        (1 / T) * sinhDivSqrt ((s ^ 2 + y) / T ^ 2) / (coshSqrt ((s ^ 2 + y) / T ^ 2) + c) := by
      ext y; rw [gapKernel_def]
    rw [heq]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hden_pos.ne'
  exact (((hasDerivAt_const (0 : ℝ) (2 * s)).sub hlog).add
    (hasDerivAt_mul_self_zero hJ_diff)).congr_deriv (by ring)

private lemma unit_affine_mem_uIcc (a b : ℝ) (y : Set.Icc (0 : ℝ) 1) :
    (b - a) * y.1 + a ∈ Set.uIcc a b := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab]; exact ⟨by nlinarith [y.2.1], by nlinarith [y.2.2]⟩
  · rw [Set.uIcc_of_ge hba]; exact ⟨by nlinarith [y.2.2], by nlinarith [y.2.1]⟩

private lemma hasFDerivAt_weighted_diff_integral {w : ℝ → ℝ} (hw : Continuous w)
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : IsOpen W) {M : (ℝ × ℝ) × ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 M W) {T a b : ℝ}
    (hmem : ∀ ξ ∈ Set.uIcc a b, ((T, (0 : ℝ)), ξ) ∈ W) {dY : ℝ → ℝ}
    (hdY : ∀ ξ ∈ Set.uIcc a b, HasDerivAt (fun y ↦ M ((T, y), ξ)) (dY ξ) 0) :
    HasFDerivAt
      (fun x : ℝ × ℝ ↦ ∫ ξ in a..b, w ξ * (M (x, ξ) - M ((x.1, 0), ξ)))
      ((∫ ξ in a..b, w ξ * dY ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, 0) := by
  let K : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ M z - M ((z.1.1, 0), z.2)
  let W' : Set ((ℝ × ℝ) × ℝ) := {z | z ∈ W ∧ ((z.1.1, (0 : ℝ)), z.2) ∈ W}
  have hW' : IsOpen W' := hW.inter (hW.preimage (by fun_prop))
  have hsub1 : W' ⊆ W := fun _ hz ↦ hz.1
  have hsub2 : Set.MapsTo (fun z : (ℝ × ℝ) × ℝ ↦ ((z.1.1, (0 : ℝ)), z.2)) W' W :=
    fun _ hz ↦ hz.2
  have hK : ContDiffOn ℝ 1 K W' :=
    (hM.mono hsub1).sub
      (hM.comp
        ((by fun_prop : ContDiff ℝ 1
          (fun z : (ℝ × ℝ) × ℝ ↦ ((z.1.1, (0 : ℝ)), z.2))).contDiffOn)
        hsub2)
  have hmem' : ∀ ξ ∈ Set.uIcc a b, ((T, (0 : ℝ)), ξ) ∈ W' :=
    fun ξ hξ ↦ ⟨hmem ξ hξ, hmem ξ hξ⟩
  have hfderiv_K : ∀ ξ ∈ Set.uIcc a b,
      fderiv ℝ (fun x : ℝ × ℝ ↦ K (x, ξ)) (T, 0) = dY ξ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro ξ hξ
    have hK_diff : DifferentiableAt ℝ K ((T, (0 : ℝ)), ξ) :=
      (hK.differentiableOn (by simp) _ (hmem' ξ hξ)).differentiableAt (hW'.mem_nhds (hmem' ξ hξ))
    have hinner_d : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ (x, ξ)) (T, (0 : ℝ)) := by fun_prop
    have hfd : HasFDerivAt (fun x : ℝ × ℝ ↦ K (x, ξ))
        (fderiv ℝ (fun x : ℝ × ℝ ↦ K (x, ξ)) (T, 0)) (T, 0) := by
      exact (DifferentiableAt.comp (T, (0 : ℝ)) hK_diff hinner_d).hasFDerivAt
    have hd1 : fderiv ℝ (fun x : ℝ × ℝ ↦ K (x, ξ)) (T, 0) (1, 0) = 0 := by
      have hc := hfd.comp_hasDerivAt T ((hasDerivAt_id' T).prodMk (hasDerivAt_const T (0 : ℝ)))
      exact hc.unique (by simpa [Function.comp_def, K] using hasDerivAt_const T (0 : ℝ))
    have hd2 : fderiv ℝ (fun x : ℝ × ℝ ↦ K (x, ξ)) (T, 0) (0, 1) = dY ξ := by
      have hc := hfd.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) T).prodMk (hasDerivAt_id' (0 : ℝ)))
      exact hc.unique
        (by simpa [Function.comp_def, K] using (hdY ξ hξ).sub_const (M ((T, 0), ξ)))
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hd1, hd2]; simp [smul_eq_mul, mul_comm]
  by_cases hab : b - a = 0
  · have heq : a = b := by linarith
    subst heq
    simpa [intervalIntegral.integral_same] using hasFDerivAt_const (0 : ℝ) ((T, (0 : ℝ)))
  · let ι : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ (b - a) * y.1 + a
    let g : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ w (ι y)
    have hg : Integrable g (Measure.comap Subtype.val volume) :=
      integrable_continuous_comap_Icc (hw.comp (by fun_prop))
    have hscaled := (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg (by fun_prop) hW' hK
      (x₀ := (T, (0 : ℝ))) (fun y ↦ hmem' (ι y) (unit_affine_mem_uIcc a b y))).const_smul (b - a)
    have hfun_eq :
        ((b - a) • fun x : ℝ × ℝ ↦
          ∫ y : Set.Icc (0 : ℝ) 1, g y • K (x, ι y) ∂(Measure.comap Subtype.val volume)) =
        fun x : ℝ × ℝ ↦ ∫ ξ in a..b, w ξ * (M (x, ξ) - M ((x.1, 0), ξ)) := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul, g, ι, K]
      rw [← intervalIntegral_unit_eq_comap (fun t ↦ w ((b - a) * t + a) *
            (M (x, (b - a) * t + a) - M ((x.1, 0), (b - a) * t + a))),
        intervalIntegral.integral_comp_mul_add
          (fun ξ ↦ w ξ * (M (x, ξ) - M ((x.1, 0), ξ))) hab]
      simp [smul_eq_mul, mul_inv_cancel_left₀ hab]
    have hderiv_eq :
        (b - a) • (∫ y : Set.Icc (0 : ℝ) 1, g y • fderiv ℝ (fun x : ℝ × ℝ ↦ K (x, ι y)) (T, 0)
            ∂(Measure.comap Subtype.val volume)) =
        (∫ ξ in a..b, w ξ * dY ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      have hcongr :
          (∫ y : Set.Icc (0 : ℝ) 1, g y • fderiv ℝ (fun x : ℝ × ℝ ↦ K (x, ι y)) (T, 0)
            ∂(Measure.comap Subtype.val volume)) =
          ∫ y : Set.Icc (0 : ℝ) 1, (w (ι y) * dY (ι y)) • ContinuousLinearMap.snd ℝ ℝ ℝ
            ∂(Measure.comap Subtype.val volume) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [g]; rw [hfderiv_K (ι y) (unit_affine_mem_uIcc a b y), smul_smul])
      rw [hcongr, integral_smul_const, smul_smul]; congr 1; dsimp [ι]
      rw [← intervalIntegral_unit_eq_comap (fun t ↦ w ((b - a) * t + a) * dY ((b - a) * t + a)),
        intervalIntegral.integral_comp_mul_add (fun ξ ↦ w ξ * dY ξ) hab]
      simp [smul_eq_mul, mul_inv_cancel_left₀ hab]
    rwa [hfun_eq, hderiv_eq] at hscaled

private def smoothPsiKernelSum (p : GrandPotentialParams) (H : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / 2) * (∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
    p.dos (ξ + p.mu) * (upStripKernel p H (x, ξ) - upStripKernel p H ((x.1, 0), ξ))) +
  (1 / 2) * (∫ ξ in spinDownLeft p.toGapParams H..spinUpRight p.toGapParams H,
    p.dos (ξ + p.mu) * (overlapSmoothKernel p H (x, ξ) - overlapSmoothKernel p H ((x.1, 0), ξ))) +
  (1 / 2) * (∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
    p.dos (ξ + p.mu) * (downStripKernel p H (x, ξ) - downStripKernel p H ((x.1, 0), ξ)))

private lemma grandPotentialDiff_sqrt_eq_smoothPsiKernelSum (p : GrandPotentialParams)
    {t H Y : ℝ} (ht : 0 < t) (hY : 0 ≤ Y) (hdos : Continuous p.dos) :
    grandPotentialDiff p t H (fun _ ↦ √Y) = smoothPsiKernelSum p H (t, Y) := by
  have hup_int : ∀ Δ a b : ℝ,
      IntervalIntegrable (fun ξ ↦ upIntegrand p t H (fun _ ↦ Δ) ξ) volume a b := fun Δ a b ↦
    (continuous_iff_continuousAt.mpr fun ξ ↦
      ((continuousOn_upIntegrand_const hdos).continuousAt
        (((isOpen_lt continuous_const continuous_fst).prod isOpen_univ).mem_nhds ⟨ht, trivial⟩))
        |>.comp_of_eq (by fun_prop : ContinuousAt (fun u : ℝ ↦ ((t, H, Δ), u)) ξ) rfl)
      |>.intervalIntegrable a b
  have hdown_int : ∀ Δ a b : ℝ,
      IntervalIntegrable (fun ξ ↦ downIntegrand p t H (fun _ ↦ Δ) ξ) volume a b := fun Δ a b ↦
    (continuous_iff_continuousAt.mpr fun ξ ↦
      ((continuousOn_downIntegrand_const hdos).continuousAt
        (((isOpen_lt continuous_const continuous_fst).prod isOpen_univ).mem_nhds ⟨ht, trivial⟩))
        |>.comp_of_eq (by fun_prop : ContinuousAt (fun u : ℝ ↦ ((t, H, Δ), u)) ξ) rfl)
      |>.intervalIntegrable a b
  rw [grandPotentialDiff_def, superGrandPotential_def, normalGrandPotential_def,
    grandPotential_def, grandPotential_def]
  set uL := spinUpLeft p.toGapParams H; set uR := spinUpRight p.toGapParams H
  set dL := spinDownLeft p.toGapParams H; set dR := spinDownRight p.toGapParams H
  rw [(intervalIntegral.integral_add_adjacent_intervals
      (hup_int (√Y) uL dL) (hup_int (√Y) dL uR)).symm,
    (intervalIntegral.integral_add_adjacent_intervals (hup_int 0 uL dL) (hup_int 0 dL uR)).symm,
    (intervalIntegral.integral_add_adjacent_intervals
      (hdown_int (√Y) dL uR) (hdown_int (√Y) uR dR)).symm,
    (intervalIntegral.integral_add_adjacent_intervals
      (hdown_int 0 dL uR) (hdown_int 0 uR dR)).symm]
  have h0 : (0 : ℝ) = √(0 : ℝ) := Real.sqrt_zero.symm
  have hI1 :
      (∫ ξ in uL..dL, upIntegrand p t H (fun _ ↦ √Y) ξ) -
        (∫ ξ in uL..dL, upIntegrand p t H (fun _ ↦ 0) ξ) =
      ∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
        p.dos (ξ + p.mu) * (upStripKernel p H ((t, Y), ξ) - upStripKernel p H ((t, 0), ξ)) := by
    rw [← intervalIntegral.integral_sub (hup_int (√Y) uL dL) (hup_int 0 uL dL)]; dsimp [uL, dL]
    rw [← stripLeftLower_eq_spinUpLeft, ← stripLeftUpper_eq_spinDownLeft]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    conv_lhs => rw [upIntegrand_eq_stripKernel p hY ξ, h0, upIntegrand_eq_stripKernel p le_rfl ξ]
    ring
  have hI2 :
      (∫ ξ in uR..dR, downIntegrand p t H (fun _ ↦ √Y) ξ) -
        (∫ ξ in uR..dR, downIntegrand p t H (fun _ ↦ 0) ξ) =
      ∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
        p.dos (ξ + p.mu) *
          (downStripKernel p H ((t, Y), ξ) - downStripKernel p H ((t, 0), ξ)) := by
    rw [← intervalIntegral.integral_sub (hdown_int (√Y) uR dR) (hdown_int 0 uR dR)]; dsimp [uR, dR]
    rw [← stripRightLower_eq_spinUpRight, ← stripRightUpper_eq_spinDownRight]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    conv_lhs => rw [downIntegrand_eq_stripKernel p hY ξ, h0,
      downIntegrand_eq_stripKernel p le_rfl ξ]
    ring
  have hIov :
      ((∫ ξ in dL..uR, upIntegrand p t H (fun _ ↦ √Y) ξ) +
        (∫ ξ in dL..uR, downIntegrand p t H (fun _ ↦ √Y) ξ)) -
      ((∫ ξ in dL..uR, upIntegrand p t H (fun _ ↦ 0) ξ) +
        (∫ ξ in dL..uR, downIntegrand p t H (fun _ ↦ 0) ξ)) =
      ∫ ξ in dL..uR, p.dos (ξ + p.mu) *
        (overlapSmoothKernel p H ((t, Y), ξ) - overlapSmoothKernel p H ((t, 0), ξ)) := by
    rw [← intervalIntegral.integral_add (hup_int (√Y) dL uR) (hdown_int (√Y) dL uR),
      ← intervalIntegral.integral_add (hup_int 0 dL uR) (hdown_int 0 dL uR),
      ← intervalIntegral.integral_sub
        ((hup_int (√Y) dL uR).add (hdown_int (√Y) dL uR))
        ((hup_int 0 dL uR).add (hdown_int 0 dL uR))]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    conv_lhs => rw [upIntegrand_add_downIntegrand_eq p ht hY ξ, h0,
      upIntegrand_add_downIntegrand_eq p ht le_rfl ξ]
    ring
  dsimp only [smoothPsiKernelSum]; linarith [hI1, hI2, hIov]

private lemma hasFDerivAt_smoothPsiKernelSum {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) (hdos : Continuous p.dos) {T H : ℝ}
    (hT : 0 < T) (hH : 0 ≤ H) (hdebye : p.muB * H < p.hbar * p.omegaD) :
    HasFDerivAt (smoothPsiKernelSum p H)
      (((1 / 4) * stripIntegralDiff p H) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, 0) := by
  have hw_cont : Continuous (fun ξ : ℝ ↦ p.dos (ξ + p.mu)) := hdos.comp (by fun_prop)
  have hfd1 := hasFDerivAt_weighted_diff_integral hw_cont
    (isOpen_awayStripDomain p.toGapParams H) (contDiffOn_upStripKernel p H)
    (a := stripLeftLower p.toGapParams H) (b := stripLeftUpper p.toGapParams H)
    (fun ξ hξ ↦ ⟨hT, by
      rw [add_zero]; exact sq_pos_of_ne_zero (shiftXi_neg_on_stripLeft hH hp.muB_pos hdebye hξ).ne⟩)
    (dY := fun ξ ↦ 1 / (2 * |shiftXi p.toGapParams H ξ|))
    (fun ξ hξ ↦ hasDerivAt_upStripKernel_Y_zero p hT
      (shiftXi_neg_on_stripLeft hH hp.muB_pos hdebye hξ).ne)
  have hfd_ov := hasFDerivAt_weighted_diff_integral hw_cont
    (isOpen_overlapDomain H) (contDiffOn_overlapSmoothKernel p H)
    (a := spinDownLeft p.toGapParams H) (b := spinUpRight p.toGapParams H)
    (fun _ _ ↦ mem_gapDomainOpen.mpr ⟨hT, by linarith [sq_pos_of_pos hT]⟩)
    (dY := fun _ ↦ 0) (fun ξ _ ↦ hasDerivAt_overlapSmoothKernel_Y_zero p hT ξ)
  have hfd2 := hasFDerivAt_weighted_diff_integral hw_cont
    (isOpen_awayStripDomain p.toGapParams H) (contDiffOn_downStripKernel p H)
    (a := stripRightLower p.toGapParams H) (b := stripRightUpper p.toGapParams H)
    (fun ξ hξ ↦ ⟨hT, by
      rw [add_zero]
      exact sq_pos_of_ne_zero (shiftXi_pos_on_stripRight hH hp.muB_pos hdebye hξ).ne'⟩)
    (dY := fun ξ ↦ -(1 / (2 * |shiftXi p.toGapParams H ξ|)))
    (fun ξ hξ ↦ hasDerivAt_downStripKernel_Y_zero p hT
      (shiftXi_pos_on_stripRight hH hp.muB_pos hdebye hξ).ne')
  have hcomb := ((hfd1.const_smul (1 / 2 : ℝ)).add (hfd_ov.const_smul (1 / 2 : ℝ))).add
    (hfd2.const_smul (1 / 2 : ℝ))
  have hfun :
      (((1 / 2 : ℝ) • fun x : ℝ × ℝ ↦
          ∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
            p.dos (ξ + p.mu) * (upStripKernel p H (x, ξ) - upStripKernel p H ((x.1, 0), ξ))) +
        ((1 / 2 : ℝ) • fun x : ℝ × ℝ ↦
          ∫ ξ in spinDownLeft p.toGapParams H..spinUpRight p.toGapParams H,
            p.dos (ξ + p.mu) *
              (overlapSmoothKernel p H (x, ξ) - overlapSmoothKernel p H ((x.1, 0), ξ))) +
        ((1 / 2 : ℝ) • fun x : ℝ × ℝ ↦
          ∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
            p.dos (ξ + p.mu) *
              (downStripKernel p H (x, ξ) - downStripKernel p H ((x.1, 0), ξ)))) =
      smoothPsiKernelSum p H := by ext x; rfl
  rw [hfun] at hcomb
  refine hcomb.congr_fderiv ?_
  simp only [smul_smul, ← add_smul, mul_zero, intervalIntegral.integral_zero]; congr 1
  have hint1 :
      (∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
        p.dos (ξ + p.mu) * (1 / (2 * |shiftXi p.toGapParams H ξ|))) =
      (1 / 2) * ∫ ξ in stripLeftLower p.toGapParams H..stripLeftUpper p.toGapParams H,
        p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hint2 :
      (∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
        p.dos (ξ + p.mu) * -(1 / (2 * |shiftXi p.toGapParams H ξ|))) =
      -(1 / 2) * ∫ ξ in stripRightLower p.toGapParams H..stripRightUpper p.toGapParams H,
        p.dos (ξ + p.mu) / |shiftXi p.toGapParams H ξ| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hint1, hint2, stripIntegralDiff_def]; ring

/-- Left temperature derivative of $t \mapsto \Psi(t, H_c(T))$ at $t = T$, approaching from the
superconducting phase $t \le T$. -/
theorem hasDerivWithinAt_psiSol_Iic_criticalField {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) (hdos : Continuous p.dos) {T : ℝ}
    (hT : 0 < T) (hT_le : T ≤ criticalTemp p.toGapParams)
    (hbound : gapFun p.toGapParams T (1.245 * T / p.muB) 0 < 0)
    (hdebye : p.muB * criticalField p.toGapParams T < p.hbar * p.omegaD) :
    HasDerivWithinAt (fun t ↦ psiSol p t (criticalField p.toGapParams T))
      (-entropyGapFormula p T) (Set.Iic T) T := by
  set H := criticalField p.toGapParams T
  have hH_nn : 0 ≤ H := criticalField_nonneg hp hT hT_le hbound.le
  have hsq0 : squaredGap p.toGapParams T H = 0 :=
    squaredGap_at_criticalField hp hT hT_le hbound.le
  have hfd := hasFDerivAt_smoothPsiKernelSum hp hdos hT hH_nn hdebye
  rw [← hsq0] at hfd
  have hcomp := hfd.comp_hasDerivWithinAt T
    ((hasDerivWithinAt_id T (Set.Iic T)).prodMk
      (hasDerivWithinAt_squaredGap_Iic_criticalField hp hT hT_le hbound))
  have hev : (fun t ↦ psiSol p t H) =ᶠ[𝓝[Set.Iic T] T]
      fun t ↦ smoothPsiKernelSum p H (t, squaredGap p.toGapParams t H) := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hT)] with t ht
    rw [psiSol_def, gapSol_def]
    exact grandPotentialDiff_sqrt_eq_smoothPsiKernelSum p ht (squaredGap_nonneg hp t H) hdos
  have hself : psiSol p T H = smoothPsiKernelSum p H (T, squaredGap p.toGapParams T H) := by
    rw [psiSol_def, gapSol_def]
    exact grandPotentialDiff_sqrt_eq_smoothPsiKernelSum p hT (squaredGap_nonneg hp T H) hdos
  refine (hcomp.congr_of_eventuallyEq hev hself).congr_deriv ?_
  simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [entropyGapFormula_def]; ring

/-- Right temperature derivative of $t \mapsto \Psi(t, H_c(T))$ at $t = T$, approaching from the
normal phase $t \ge T$ where $\Psi(t, H_c(T))$ vanishes identically. -/
theorem hasDerivWithinAt_psiSol_Ici_criticalField {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p.toGapParams)
    (hbound : gapFun p.toGapParams T (1.245 * T / p.muB) 0 ≤ 0) :
    HasDerivWithinAt (fun t ↦ psiSol p t (criticalField p.toGapParams T)) 0 (Set.Ici T) T := by
  set H := criticalField p.toGapParams T
  have hH_nn : 0 ≤ H := criticalField_nonneg hp hT hT_le hbound
  have hH_le : H ≤ 1.245 * T / p.muB := criticalField_le hp hT hT_le hbound
  have hH_sp : gapFun p.toGapParams T H 0 = 0 := criticalField_spec hp hT hT_le hbound
  have hHT : p.muB * H / T ≤ 1.245 :=
    (div_le_iff₀ hT).mpr (by linarith [(le_div_iff₀ hp.muB_pos).mp hH_le])
  have hzero_on : ∀ t ∈ Set.Ici T, psiSol p t H = 0 := by
    intro t ht
    rcases (ht : T ≤ t).eq_or_lt with rfl | hlt
    · exact psiSol_at_criticalField hp hT hT_le hbound
    · have hanti := strictAntiOn_gapFun_T hp hT hH_nn hHT le_rfl
        Set.self_mem_Ici (Set.mem_Ici.mpr hlt.le) hlt
      exact psiSol_eq_zero_of_gapFun_nonpos hp (by linarith)
  exact (hasDerivWithinAt_const T (Set.Ici T) (0 : ℝ)).congr hzero_on
    (psiSol_at_criticalField hp hT hT_le hbound)

/-- Identification of the thermodynamic entropy gap `entropyGap p T` with the explicit closed-form
strip integral expression `entropyGapFormula p T`. -/
theorem entropyGap_eq_formula {p : GrandPotentialParams} (hp : p.toGapParams.IsPositive)
    (hdos : Continuous p.dos) {T : ℝ} (hT : 0 < T) (hT_le : T ≤ criticalTemp p.toGapParams)
    (hbound : gapFun p.toGapParams T (1.245 * T / p.muB) 0 < 0)
    (hdebye : p.muB * criticalField p.toGapParams T < p.hbar * p.omegaD) :
    entropyGap p T = entropyGapFormula p T := by
  rw [entropyGap_def,
    (hasDerivWithinAt_psiSol_Iic_criticalField hp hdos hT hT_le hbound hdebye).derivWithin
      (uniqueDiffWithinAt_Iic T), neg_neg]

/-- When the density of states `p.dos` is constant, the entropy gap vanishes identically. -/
theorem entropyGap_eq_zero_of_const_dos {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) {c : ℝ} (hdos : ∀ x, p.dos x = c) {T : ℝ}
    (hT : 0 < T) (hT_le : T ≤ criticalTemp p.toGapParams)
    (hbound : gapFun p.toGapParams T (1.245 * T / p.muB) 0 < 0)
    (hdebye : p.muB * criticalField p.toGapParams T < p.hbar * p.omegaD) :
    entropyGap p T = 0 := by
  have hdos_cont : Continuous p.dos := by
    have heq : p.dos = fun _ ↦ c := funext hdos
    rw [heq]; exact continuous_const
  rw [entropyGap_eq_formula hp hdos_cont hT hT_le hbound hdebye, entropyGapFormula_def,
    stripIntegralDiff_const_dos p hdos, mul_zero]

/-- Strict negativity of the entropy gap $\Delta S < 0$, explicit strip-integral formula, and
non-differentiability of $t \mapsto \Psi(t, H_c(T))$ at $t = T$ (first-order phase transition)
for $0 < T < \tau_1$ under a continuous density of states strictly increasing on the active energy
interval. -/
theorem entropyGap_neg {p : GrandPotentialParams} (hp : p.toGapParams.IsPositive)
    (hdos_cont : Continuous p.dos) {T : ℝ} (hT : 0 < T)
    (hT_lt : T < criticalTemp p.toGapParams)
    (hbound : gapFun p.toGapParams T (1.245 * T / p.muB) 0 < 0)
    (hdebye : p.muB * criticalField p.toGapParams T < p.hbar * p.omegaD)
    (hdos_mono : StrictMonoOn p.dos
      (Set.Icc (stripLeftLower p.toGapParams (criticalField p.toGapParams T) + p.mu)
        (stripRightUpper p.toGapParams (criticalField p.toGapParams T) + p.mu))) :
    entropyGap p T = entropyGapFormula p T ∧
      entropyGap p T < 0 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ psiSol p t (criticalField p.toGapParams T)) T := by
  set H := criticalField p.toGapParams T
  have hH_pos : 0 < H := criticalField_pos_of_lt hp hT hT_lt hbound.le
  have hH_le : H ≤ 1.245 * T / p.muB := criticalField_le hp hT hT_lt.le hbound.le
  have hHT : p.muB * H / T ≤ 1.245 :=
    (div_le_iff₀ hT).mpr (by linarith [(le_div_iff₀ hp.muB_pos).mp hH_le])
  have hf_neg : partialTSquaredGap p.toGapParams T H < 0 :=
    partialTSquaredGap_neg hp hT hH_pos.le hHT
  have hstrip_neg : stripIntegralDiff p H < 0 :=
    stripIntegralDiff_neg hp hH_pos hdebye hdos_cont hdos_mono
  have heq : entropyGap p T = entropyGapFormula p T :=
    entropyGap_eq_formula hp hdos_cont hT hT_lt.le hbound hdebye
  have hform_neg : entropyGapFormula p T < 0 := by
    rw [entropyGapFormula_def]
    linarith [mul_pos_of_neg_of_neg hf_neg hstrip_neg]
  refine ⟨heq, heq.trans_lt hform_neg, fun hdiff ↦ ?_⟩
  have hleft := hasDerivWithinAt_psiSol_Iic_criticalField hp hdos_cont hT hT_lt.le hbound hdebye
  have hright := hasDerivWithinAt_psiSol_Ici_criticalField hp hT hT_lt.le hbound.le
  have hd_left : deriv (fun t ↦ psiSol p t H) T = -entropyGapFormula p T :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic T)).derivWithin
      (uniqueDiffWithinAt_Iic T)).symm.trans (hleft.derivWithin (uniqueDiffWithinAt_Iic T))
  have hd_right : deriv (fun t ↦ psiSol p t H) T = 0 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici T)).derivWithin
      (uniqueDiffWithinAt_Ici T)).symm.trans (hright.derivWithin (uniqueDiffWithinAt_Ici T))
  linarith

/-- Box version of the first-order phase transition on $T \in [T_0, \tau_1)$ under
$F(T_0, 1.24\,T_0 / \mu_B, 0) \le 0$ and $1.24\,T_0 < \hbar \omega_D$. -/
theorem firstOrder_phase_transition_box {p : GrandPotentialParams}
    (hp : p.toGapParams.IsPositive) (hdos_cont : Continuous p.dos) {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p.toGapParams T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hdebye : 1.24 * T₀ < p.hbar * p.omegaD)
    (hT : T ∈ Set.Ico T₀ (criticalTemp p.toGapParams))
    (hdos_mono : StrictMonoOn p.dos
      (Set.Icc (stripLeftLower p.toGapParams (criticalField p.toGapParams T) + p.mu)
        (stripRightUpper p.toGapParams (criticalField p.toGapParams T) + p.mu))) :
    entropyGap p T = entropyGapFormula p T ∧
      entropyGap p T < 0 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ psiSol p t (criticalField p.toGapParams T)) T := by
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
  set H₀ := 1.24 * T₀ / p.muB
  have hH₀_nn : 0 ≤ H₀ := div_nonneg (mul_nonneg (by norm_num) hT₀.le) hp.muB_pos.le
  have hHT₀ : p.muB * H₀ / T₀ ≤ 1.245 := by
    dsimp [H₀]; rw [mul_div_cancel₀ _ hp.muB_pos.ne', mul_div_cancel_right₀ _ hT₀.ne']; norm_num
  have hle_H₀ : gapFun p.toGapParams T H₀ 0 ≤ gapFun p.toGapParams T₀ H₀ 0 := by
    rcases hT.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_gapFun_T hp hT₀ hH₀_nn hHT₀ le_rfl
        Set.self_mem_Ici (Set.mem_Ici.mpr hlt.le) hlt).le
  have hH₀_lt : H₀ < 1.245 * T / p.muB :=
    div_lt_div_of_pos_right (by linarith [hT.1]) hp.muB_pos
  have hmax_nn : 0 ≤ 1.245 * T / p.muB :=
    div_nonneg (mul_nonneg (by norm_num) hTpos.le) hp.muB_pos.le
  have hbd_T : gapFun p.toGapParams T (1.245 * T / p.muB) 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hTpos le_rfl ⟨hH₀_nn, hH₀_lt.le⟩
      (Set.right_mem_Icc.mpr hmax_nn) hH₀_lt
    linarith
  have hHc_box : criticalField p.toGapParams T ≤ H₀ :=
    criticalField_le_box hp hT₀ hbound ⟨hT.1, hT.2.le⟩
  have hdeb_T : p.muB * criticalField p.toGapParams T < p.hbar * p.omegaD := by
    calc
      p.muB * criticalField p.toGapParams T ≤ p.muB * H₀ :=
        mul_le_mul_of_nonneg_left hHc_box hp.muB_pos.le
      _ = 1.24 * T₀ := by dsimp [H₀]; rw [mul_div_cancel₀ _ hp.muB_pos.ne']
      _ < p.hbar * p.omegaD := hdebye
  exact entropyGap_neg hp hdos_cont hTpos hT.2 hbd_T hdeb_T hdos_mono

/-- At the zero-field critical temperature $T = \tau_1$ (where $H_c(\tau_1) = 0$), the entropy gap
vanishes and $t \mapsto \Psi(t, 0)$ is two-sided differentiable with derivative `0`, confirming
that the superconducting transition without an external magnetic field is not of the first order.
-/
theorem entropyGap_at_criticalTemp {p : GrandPotentialParams} (hp : p.toGapParams.IsPositive)
    (hdos : Continuous p.dos) :
    HasDerivAt (fun t ↦ psiSol p t 0) 0 (criticalTemp p.toGapParams) ∧
      entropyGap p (criticalTemp p.toGapParams) = 0 := by
  set τ₁ := criticalTemp p.toGapParams
  have hτ : 0 < τ₁ := criticalTemp_pos hp
  have hmax_pos : 0 < 1.245 * τ₁ / p.muB := div_pos (mul_pos (by norm_num) hτ) hp.muB_pos
  have hbd_τ₁ : gapFun p.toGapParams τ₁ (1.245 * τ₁ / p.muB) 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl (Set.left_mem_Icc.mpr hmax_pos.le)
      (Set.right_mem_Icc.mpr hmax_pos.le) hmax_pos
    linarith [criticalTemp_spec hp]
  have hHc0 : criticalField p.toGapParams τ₁ = 0 := criticalField_at_criticalTemp hp
  have hdeb0 : p.muB * criticalField p.toGapParams τ₁ < p.hbar * p.omegaD := by
    rw [hHc0, mul_zero]; exact hp.debye_pos
  have hform0 : entropyGapFormula p τ₁ = 0 := by
    rw [entropyGapFormula_def, hHc0, stripIntegralDiff_zero, mul_zero]
  have hleft := hasDerivWithinAt_psiSol_Iic_criticalField hp hdos hτ le_rfl hbd_τ₁ hdeb0
  have hright := hasDerivWithinAt_psiSol_Ici_criticalField hp hτ le_rfl hbd_τ₁.le
  rw [hHc0, hform0, neg_zero] at hleft
  rw [hHc0] at hright
  have hunion : HasDerivWithinAt (fun t ↦ psiSol p t 0) 0 (Set.Iic τ₁ ∪ Set.Ici τ₁) τ₁ :=
    hleft.union hright
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact ⟨hunion, by rw [entropyGap_eq_formula hp hdos hτ le_rfl hbd_τ₁ hdeb0, hform0]⟩

/-! ### 5. Concrete intended-domain witnesses on `sampleGPParams` and 3D free-electron DOS -/

/-- Joint intended-domain verification on `sampleGPParams` at $T_0 = 1/2$:
global box continuity of $\Psi$, negative entropy gap and first-order non-differentiability along
$T \in [1/2, \tau_1)$, and vanishing entropy gap with two-sided zero derivative at $(\tau_1, 0)$.
-/
theorem sampleGPParams_firstOrder_phase_transition :
    ContinuousOn (fun q : ℝ × ℝ ↦ psiSol sampleGPParams q.1 q.2)
        (gapFieldBox sampleGapParams (1 / 2)) ∧
      (∀ T ∈ Set.Ico (1 / 2 : ℝ) (criticalTemp sampleGapParams),
        entropyGap sampleGPParams T = entropyGapFormula sampleGPParams T ∧
        entropyGap sampleGPParams T < 0 ∧
        ¬ DifferentiableAt ℝ
          (fun t ↦ psiSol sampleGPParams t (criticalField sampleGapParams T)) T) ∧
      HasDerivAt (fun t ↦ psiSol sampleGPParams t 0) 0 (criticalTemp sampleGapParams) ∧
      entropyGap sampleGPParams (criticalTemp sampleGapParams) = 0 := by
  have hT₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp : sampleGPParams.toGapParams.IsPositive :=
    sampleGPParams_isPositive.toGapParams_isPositive
  have hbd : gapFun sampleGPParams.toGapParams (1 / 2)
      (1.24 * (1 / 2) / sampleGPParams.muB) 0 ≤ 0 := by
    rw [sampleGPParams_toGapParams]; exact sampleGapParams_half_maxH_neg.le
  have hdeb : 1.24 * (1 / 2 : ℝ) < sampleGPParams.hbar * sampleGPParams.omegaD := by
    rw [sampleGPParams_toGapParams, sampleGapParams_hbar, sampleGapParams_omegaD]; norm_num
  have hc := continuousOn_psiSol_box hp hT₀ continuous_sampleGPParams_dos
  have hτ := entropyGap_at_criticalTemp hp continuous_sampleGPParams_dos
  rw [sampleGPParams_toGapParams] at hc hτ
  refine ⟨hc, fun T hT ↦ ?_, hτ⟩
  have hT' : T ∈ Set.Ico (1 / 2 : ℝ) (criticalTemp sampleGPParams.toGapParams) := by
    rwa [sampleGPParams_toGapParams]
  have hres := firstOrder_phase_transition_box hp continuous_sampleGPParams_dos hT₀ hbd hdeb hT'
    (strictMono_sampleGPParams_dos.strictMonoOn _)
  rwa [sampleGPParams_toGapParams] at hres

/-- Concrete 3D free-electron witness for `GrandPotentialParams` extending `sampleGapParams` with
chemical potential $\mu = 5$, effective mass $m = 1$, and square-root density of states
$D(\varepsilon) = \sqrt{\varepsilon}$ supported on $[0, \infty)$. -/
def freeElectronGPParams : GrandPotentialParams :=
  ⟨sampleGapParams, 5, 1, Real.sqrt⟩

/-- Definitional unfolding of `freeElectronGPParams`. -/
theorem freeElectronGPParams_def :
    freeElectronGPParams = ⟨sampleGapParams, 5, 1, Real.sqrt⟩ := (rfl)

/-- Underlying `GapParams` of `freeElectronGPParams`. -/
@[simp] theorem freeElectronGPParams_toGapParams :
    freeElectronGPParams.toGapParams = sampleGapParams := (rfl)
/-- Chemical potential of `freeElectronGPParams`. -/
@[simp] theorem freeElectronGPParams_mu : freeElectronGPParams.mu = 5 := (rfl)
/-- Density of states of `freeElectronGPParams`. -/
@[simp] theorem freeElectronGPParams_dos (ε : ℝ) : freeElectronGPParams.dos ε = √ε := (rfl)

/-- Joint first-order phase transition verification for the 3D free-electron square-root density
of states `freeElectronGPParams` on $[1/2, \tau_1)$. -/
theorem freeElectronGPParams_firstOrder_phase_transition :
    ContinuousOn (fun q : ℝ × ℝ ↦ psiSol freeElectronGPParams q.1 q.2)
        (gapFieldBox sampleGapParams (1 / 2)) ∧
      (∀ T ∈ Set.Ico (1 / 2 : ℝ) (criticalTemp sampleGapParams),
        entropyGap freeElectronGPParams T = entropyGapFormula freeElectronGPParams T ∧
        entropyGap freeElectronGPParams T < 0 ∧
        ¬ DifferentiableAt ℝ
          (fun t ↦ psiSol freeElectronGPParams t (criticalField sampleGapParams T)) T) ∧
      HasDerivAt (fun t ↦ psiSol freeElectronGPParams t 0) 0 (criticalTemp sampleGapParams) ∧
      entropyGap freeElectronGPParams (criticalTemp sampleGapParams) = 0 := by
  have hT₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp : freeElectronGPParams.toGapParams.IsPositive := by
    rw [freeElectronGPParams_toGapParams]; exact sampleGapParams_isPositive
  have hbd : gapFun freeElectronGPParams.toGapParams (1 / 2)
      (1.24 * (1 / 2) / freeElectronGPParams.muB) 0 ≤ 0 := by
    rw [freeElectronGPParams_toGapParams]; exact sampleGapParams_half_maxH_neg.le
  have hdeb : 1.24 * (1 / 2 : ℝ) < freeElectronGPParams.hbar * freeElectronGPParams.omegaD := by
    rw [freeElectronGPParams_toGapParams, sampleGapParams_hbar, sampleGapParams_omegaD]; norm_num
  have hdos_cont : Continuous freeElectronGPParams.dos := by
    have heq : freeElectronGPParams.dos = Real.sqrt := funext freeElectronGPParams_dos
    rw [heq]; exact Real.continuous_sqrt
  have hc := continuousOn_psiSol_box hp hT₀ hdos_cont
  have hτ := entropyGap_at_criticalTemp hp hdos_cont
  rw [freeElectronGPParams_toGapParams] at hc hτ
  refine ⟨hc, fun T hT ↦ ?_, hτ⟩
  have hbox := sampleGapParams_criticalField_box T ⟨hT.1, hT.2.le⟩
  have hmono : StrictMonoOn freeElectronGPParams.dos
      (Set.Icc (stripLeftLower freeElectronGPParams.toGapParams
          (criticalField freeElectronGPParams.toGapParams T) + freeElectronGPParams.mu)
        (stripRightUpper freeElectronGPParams.toGapParams
          (criticalField freeElectronGPParams.toGapParams T) + freeElectronGPParams.mu)) := by
    rw [freeElectronGPParams_toGapParams, freeElectronGPParams_mu]
    intro x hx y _ hxy
    rw [freeElectronGPParams_dos, freeElectronGPParams_dos]
    refine Real.sqrt_lt_sqrt ?_ hxy
    have hlow := hx.1
    rw [stripLeftLower_def] at hlow
    simp only [sampleGapParams_hbar, sampleGapParams_omegaD, sampleGapParams_a, sampleGapParams_b,
      sampleGapParams_muB] at hlow hbox
    nlinarith [hbox.1, hbox.2.1]
  have hT' : T ∈ Set.Ico (1 / 2 : ℝ) (criticalTemp freeElectronGPParams.toGapParams) := by
    rwa [freeElectronGPParams_toGapParams]
  have hres := firstOrder_phase_transition_box hp hdos_cont hT₀ hbd hdeb hT' hmono
  rwa [freeElectronGPParams_toGapParams] at hres

end Papers.arxiv_2501_12609

end

end
